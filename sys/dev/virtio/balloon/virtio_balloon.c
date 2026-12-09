/*-
 * SPDX-License-Identifier: BSD-2-Clause
 *
 * Copyright (c) 2011, Bryan Venteicher <bryanv@FreeBSD.org>
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions
 * are met:
 * 1. Redistributions of source code must retain the above copyright
 *    notice unmodified, this list of conditions, and the following
 *    disclaimer.
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the distribution.
 *
 * THIS SOFTWARE IS PROVIDED BY THE AUTHOR ``AS IS'' AND ANY EXPRESS OR
 * IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES
 * OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
 * IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY DIRECT, INDIRECT,
 * INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT
 * NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 * THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF
 * THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */

/* Driver for VirtIO memory balloon devices. */

#include <sys/param.h>
#include <sys/systm.h>
#include <sys/kernel.h>
#include <sys/endian.h>
#include <sys/eventhandler.h>
#include <sys/kthread.h>
#include <sys/malloc.h>
#include <sys/module.h>
#include <sys/sglist.h>
#include <sys/sysctl.h>
#include <sys/lock.h>
#include <sys/mutex.h>
#include <sys/queue.h>
#include <sys/vmmeter.h>

#include <vm/vm.h>
#include <vm/vm_extern.h>
#include <vm/vm_page.h>
#include <vm/vm_pageout.h>
#include <vm/swap_pager.h>

#include <machine/bus.h>
#include <machine/resource.h>
#include <sys/bus.h>
#include <sys/rman.h>

#include <dev/virtio/virtio.h>
#include <dev/virtio/virtqueue.h>
#include <dev/virtio/balloon/virtio_balloon.h>

#include "virtio_if.h"

struct vtballoon_softc {
	device_t		 vtballoon_dev;
	struct mtx		 vtballoon_mtx;
	uint64_t		 vtballoon_features;
	uint32_t		 vtballoon_flags;
#define VTBALLOON_FLAG_DETACH	 0x01
#define VTBALLOON_FLAG_GUEST_LOWMEM 0x02
#define VTBALLOON_FLAG_WANTSIZE	 0x04

	struct virtqueue	*vtballoon_inflate_vq;
	struct virtqueue	*vtballoon_deflate_vq;
	struct virtqueue	*vtballoon_stats_vq;

	struct virtio_balloon_stat vtballoon_stats[VIRTIO_BALLOON_S_NR];

	uint32_t		 vtballoon_desired_npages;
	uint32_t		 vtballoon_current_npages;
	TAILQ_HEAD(,vm_page)	 vtballoon_pages;

	struct thread		*vtballoon_td;
	uint32_t		*vtballoon_page_frames;
	int			 vtballoon_timeout;

	eventhandler_tag	 vtballoon_lowmem_tag;
	uint64_t		 vtballoon_lowmem_deflations;
	uint64_t		 vtballoon_lowmem_pages;
};

static struct virtio_feature_desc vtballoon_feature_desc[] = {
	{ VIRTIO_BALLOON_F_MUST_TELL_HOST,	"MustTellHost"	},
	{ VIRTIO_BALLOON_F_STATS_VQ,		"StatsVq"	},
	{ VIRTIO_BALLOON_F_DEFLATE_ON_OOM,	"DeflateOnOOM"	},

	{ 0, NULL }
};

static int	vtballoon_probe(device_t);
static int	vtballoon_attach(device_t);
static int	vtballoon_detach(device_t);
static int	vtballoon_attach_completed(device_t);
static int	vtballoon_config_change(device_t);

static int	vtballoon_negotiate_features(struct vtballoon_softc *);
static int	vtballoon_setup_features(struct vtballoon_softc *);
static int	vtballoon_alloc_virtqueues(struct vtballoon_softc *);

static void	vtballoon_vq_intr(void *);
static void	vtballoon_stats_vq_intr(void *);

static void	vtballoon_inflate(struct vtballoon_softc *, int);
static void	vtballoon_deflate(struct vtballoon_softc *, int);

static void	vtballoon_send_page_frames(struct vtballoon_softc *,
		    struct virtqueue *, int);

static void	vtballoon_pop(struct vtballoon_softc *);
static void	vtballoon_stop(struct vtballoon_softc *);

static vm_page_t
		vtballoon_alloc_page(struct vtballoon_softc *);
static void	vtballoon_free_page(struct vtballoon_softc *, vm_page_t);

static int	vtballoon_sleep(struct vtballoon_softc *, uint32_t *,
		    uint32_t *);
static bool	vtballoon_guest_lowmem_deflate(struct vtballoon_softc *);
static void	vtballoon_thread(void *);
static void	vtballoon_guest_lowmem(void *, int);
static void	vtballoon_setup_sysctl(struct vtballoon_softc *);

static u_int	vtballoon_inflate_limit(void);
static void	vtballoon_set_stat(struct vtballoon_softc *, int, uint16_t,
		    uint64_t);
static int	vtballoon_update_stats(struct vtballoon_softc *);
static void	vtballoon_stats_enqueue(struct vtballoon_softc *);

#define vtballoon_modern(_sc) \
    (((_sc)->vtballoon_features & VIRTIO_F_VERSION_1) != 0)

/* Features desired/implemented by this driver. */
#define VTBALLOON_FEATURES		\
    (VIRTIO_BALLOON_F_MUST_TELL_HOST | VIRTIO_BALLOON_F_STATS_VQ | \
     VIRTIO_BALLOON_F_DEFLATE_ON_OOM)

/* Timeout between retries when the balloon needs inflating. */
#define VTBALLOON_LOWMEM_TIMEOUT	hz

/*
 * Maximum number of pages we'll request to inflate or deflate
 * the balloon in one virtqueue request. Both Linux and NetBSD
 * have settled on 256, doing up to 1MB at a time.
 */
#define VTBALLOON_PAGES_PER_REQUEST	256

/*
 * Minimum number of pages to return to the guest for each guest low memory
 * event.  This matches the amount Linux releases from its OOM notifier.
 */
#define VTBALLOON_LOWMEM_PAGES		256

/* Must be able to fix all pages frames in one page (segment). */
CTASSERT(VTBALLOON_PAGES_PER_REQUEST * sizeof(uint32_t) <= PAGE_SIZE);

#define VTBALLOON_MTX(_sc)		&(_sc)->vtballoon_mtx
#define VTBALLOON_LOCK_INIT(_sc, _name)	mtx_init(VTBALLOON_MTX((_sc)), _name, \
					    "VirtIO Balloon Lock", MTX_DEF)
#define VTBALLOON_LOCK(_sc)		mtx_lock(VTBALLOON_MTX((_sc)))
#define VTBALLOON_UNLOCK(_sc)		mtx_unlock(VTBALLOON_MTX((_sc)))
#define VTBALLOON_LOCK_DESTROY(_sc)	mtx_destroy(VTBALLOON_MTX((_sc)))
#define VTBALLOON_LOCK_ASSERT(_sc)	mtx_assert(VTBALLOON_MTX(_sc), MA_OWNED)

static device_method_t vtballoon_methods[] = {
	/* Device methods. */
	DEVMETHOD(device_probe,		vtballoon_probe),
	DEVMETHOD(device_attach,	vtballoon_attach),
	DEVMETHOD(device_detach,	vtballoon_detach),

	/* VirtIO methods. */
	DEVMETHOD(virtio_attach_completed, vtballoon_attach_completed),
	DEVMETHOD(virtio_config_change, vtballoon_config_change),

	DEVMETHOD_END
};

static driver_t vtballoon_driver = {
	"vtballoon",
	vtballoon_methods,
	sizeof(struct vtballoon_softc)
};

VIRTIO_DRIVER_MODULE(virtio_balloon, vtballoon_driver, 0, 0);
MODULE_VERSION(virtio_balloon, 1);
MODULE_DEPEND(virtio_balloon, virtio, 1, 1, 1);

VIRTIO_SIMPLE_PNPINFO(virtio_balloon, VIRTIO_ID_BALLOON,
    "VirtIO Balloon Adapter");

static int
vtballoon_probe(device_t dev)
{
	return (VIRTIO_SIMPLE_PROBE(dev, virtio_balloon));
}

static int
vtballoon_attach(device_t dev)
{
	struct vtballoon_softc *sc;
	int error;

	sc = device_get_softc(dev);
	sc->vtballoon_dev = dev;
	virtio_set_feature_desc(dev, vtballoon_feature_desc);

	VTBALLOON_LOCK_INIT(sc, device_get_nameunit(dev));
	TAILQ_INIT(&sc->vtballoon_pages);

	vtballoon_setup_sysctl(sc);

	error = vtballoon_setup_features(sc);
	if (error) {
		device_printf(dev, "cannot setup features\n");
		goto fail;
	}

	sc->vtballoon_page_frames = malloc(VTBALLOON_PAGES_PER_REQUEST *
	    sizeof(uint32_t), M_DEVBUF, M_NOWAIT | M_ZERO);
	if (sc->vtballoon_page_frames == NULL) {
		error = ENOMEM;
		device_printf(dev,
		    "cannot allocate page frame request array\n");
		goto fail;
	}

	error = vtballoon_alloc_virtqueues(sc);
	if (error) {
		device_printf(dev, "cannot allocate virtqueues\n");
		goto fail;
	}

	error = virtio_setup_intr(dev, INTR_TYPE_MISC);
	if (error) {
		device_printf(dev, "cannot setup virtqueue interrupts\n");
		goto fail;
	}

	/* Read the host's target when the thread starts. */
	sc->vtballoon_flags |= VTBALLOON_FLAG_WANTSIZE;

	error = kthread_add(vtballoon_thread, sc, NULL, &sc->vtballoon_td,
	    0, 0, "virtio_balloon");
	if (error) {
		device_printf(dev, "cannot create balloon kthread\n");
		goto fail;
	}

	virtqueue_enable_intr(sc->vtballoon_inflate_vq);
	virtqueue_enable_intr(sc->vtballoon_deflate_vq);

	/*
	 * vm_lowmem is raised by this guest's own VM system when it is
	 * short of memory; it is not a request from the host.
	 */
	if (virtio_with_feature(dev, VIRTIO_BALLOON_F_DEFLATE_ON_OOM))
		sc->vtballoon_lowmem_tag = EVENTHANDLER_REGISTER(vm_lowmem,
		    vtballoon_guest_lowmem, sc, LOWMEM_PRI_DEFAULT);

fail:
	if (error)
		vtballoon_detach(dev);

	return (error);
}

static int
vtballoon_detach(device_t dev)
{
	struct vtballoon_softc *sc;

	sc = device_get_softc(dev);

	if (sc->vtballoon_lowmem_tag != NULL) {
		EVENTHANDLER_DEREGISTER(vm_lowmem, sc->vtballoon_lowmem_tag);
		sc->vtballoon_lowmem_tag = NULL;
	}

	if (sc->vtballoon_td != NULL) {
		VTBALLOON_LOCK(sc);
		sc->vtballoon_flags |= VTBALLOON_FLAG_DETACH;
		wakeup_one(sc);
		msleep(sc->vtballoon_td, VTBALLOON_MTX(sc), 0, "vtbdth", 0);
		VTBALLOON_UNLOCK(sc);

		sc->vtballoon_td = NULL;
	}

	if (device_is_attached(dev)) {
		vtballoon_pop(sc);
		vtballoon_stop(sc);
	}

	if (sc->vtballoon_page_frames != NULL) {
		free(sc->vtballoon_page_frames, M_DEVBUF);
		sc->vtballoon_page_frames = NULL;
	}

	VTBALLOON_LOCK_DESTROY(sc);

	return (0);
}

/*
 * The stats virtqueue works in reverse: the host requests statistics by
 * returning the buffer we made available to it.  The initial buffer must
 * not be announced before DRIVER_OK is set, and that happens only after
 * vtballoon_attach() returns, so post it here.
 */
static int
vtballoon_attach_completed(device_t dev)
{
	struct vtballoon_softc *sc;
	struct virtqueue *vq;

	sc = device_get_softc(dev);
	vq = sc->vtballoon_stats_vq;

	if (vq != NULL) {
		VTBALLOON_LOCK(sc);
		vtballoon_stats_enqueue(sc);
		virtqueue_enable_intr(vq);
		virtqueue_notify(vq);
		VTBALLOON_UNLOCK(sc);
	}

	return (0);
}

static int
vtballoon_config_change(device_t dev)
{
	struct vtballoon_softc *sc;

	sc = device_get_softc(dev);

	VTBALLOON_LOCK(sc);
	sc->vtballoon_flags |= VTBALLOON_FLAG_WANTSIZE;
	wakeup_one(sc);
	VTBALLOON_UNLOCK(sc);

	return (1);
}

static int
vtballoon_negotiate_features(struct vtballoon_softc *sc)
{
	device_t dev;
	uint64_t features;

	dev = sc->vtballoon_dev;
	features = VTBALLOON_FEATURES;

	sc->vtballoon_features = virtio_negotiate_features(dev, features);
	return (virtio_finalize_features(dev));
}

static int
vtballoon_setup_features(struct vtballoon_softc *sc)
{
	int error;

	error = vtballoon_negotiate_features(sc);
	if (error)
		return (error);

	return (0);
}

static int
vtballoon_alloc_virtqueues(struct vtballoon_softc *sc)
{
	device_t dev;
	struct vq_alloc_info vq_info[3];
	int nvqs;

	dev = sc->vtballoon_dev;
	nvqs = 2;

	VQ_ALLOC_INFO_INIT(&vq_info[0], 0, vtballoon_vq_intr, sc,
	    &sc->vtballoon_inflate_vq, "%s inflate", device_get_nameunit(dev));

	VQ_ALLOC_INFO_INIT(&vq_info[1], 0, vtballoon_vq_intr, sc,
	    &sc->vtballoon_deflate_vq, "%s deflate", device_get_nameunit(dev));

	if (virtio_with_feature(dev, VIRTIO_BALLOON_F_STATS_VQ)) {
		VQ_ALLOC_INFO_INIT(&vq_info[2], 0, vtballoon_stats_vq_intr, sc,
		    &sc->vtballoon_stats_vq, "%s stats",
		    device_get_nameunit(dev));
		nvqs++;
	}

	return (virtio_alloc_virtqueues(dev, nvqs, vq_info));
}

static void
vtballoon_vq_intr(void *xsc)
{
	struct vtballoon_softc *sc;

	sc = xsc;

	VTBALLOON_LOCK(sc);
	wakeup_one(sc);
	VTBALLOON_UNLOCK(sc);
}

static void
vtballoon_stats_vq_intr(void *xsc)
{
	struct vtballoon_softc *sc;
	struct virtqueue *vq;

	sc = xsc;
	vq = sc->vtballoon_stats_vq;

	VTBALLOON_LOCK(sc);
	if (sc->vtballoon_flags & VTBALLOON_FLAG_DETACH)
		goto out;

again:
	/* Refill the buffer the host returned with fresh statistics. */
	while (virtqueue_dequeue(vq, NULL) != NULL) {
		vtballoon_stats_enqueue(sc);
		virtqueue_notify(vq);
	}

	if (virtqueue_enable_intr(vq) != 0) {
		virtqueue_disable_intr(vq);
		goto again;
	}

out:
	VTBALLOON_UNLOCK(sc);
}

static void
vtballoon_inflate(struct vtballoon_softc *sc, int npages)
{
	struct virtqueue *vq;
	vm_page_t m;
	u_int limit;
	int i;

	vq = sc->vtballoon_inflate_vq;

	if (npages > VTBALLOON_PAGES_PER_REQUEST)
		npages = VTBALLOON_PAGES_PER_REQUEST;

	limit = vtballoon_inflate_limit();
	if (npages > limit) {
		npages = limit;
		sc->vtballoon_timeout = VTBALLOON_LOWMEM_TIMEOUT;
	}

	for (i = 0; i < npages; i++) {
		if ((m = vtballoon_alloc_page(sc)) == NULL) {
			sc->vtballoon_timeout = VTBALLOON_LOWMEM_TIMEOUT;
			break;
		}

		sc->vtballoon_page_frames[i] =
		    VM_PAGE_TO_PHYS(m) >> VIRTIO_BALLOON_PFN_SHIFT;

		KASSERT(m->a.queue == PQ_NONE,
		    ("%s: allocated page %p on queue", __func__, m));
		TAILQ_INSERT_TAIL(&sc->vtballoon_pages, m, plinks.q);
	}

	if (i > 0)
		vtballoon_send_page_frames(sc, vq, i);
}

static void
vtballoon_deflate(struct vtballoon_softc *sc, int npages)
{
	TAILQ_HEAD(, vm_page) free_pages;
	struct virtqueue *vq;
	vm_page_t m;
	int i;

	vq = sc->vtballoon_deflate_vq;
	TAILQ_INIT(&free_pages);

	if (npages > VTBALLOON_PAGES_PER_REQUEST)
		npages = VTBALLOON_PAGES_PER_REQUEST;

	for (i = 0; i < npages; i++) {
		m = TAILQ_FIRST(&sc->vtballoon_pages);
		KASSERT(m != NULL, ("%s: no more pages to deflate", __func__));

		sc->vtballoon_page_frames[i] =
		    VM_PAGE_TO_PHYS(m) >> VIRTIO_BALLOON_PFN_SHIFT;

		TAILQ_REMOVE(&sc->vtballoon_pages, m, plinks.q);
		TAILQ_INSERT_TAIL(&free_pages, m, plinks.q);
	}

	if (i > 0) {
		/* Always tell host first before freeing the pages. */
		vtballoon_send_page_frames(sc, vq, i);

		while ((m = TAILQ_FIRST(&free_pages)) != NULL) {
			TAILQ_REMOVE(&free_pages, m, plinks.q);
			vtballoon_free_page(sc, m);
		}
	}

	KASSERT((TAILQ_EMPTY(&sc->vtballoon_pages) &&
	    sc->vtballoon_current_npages == 0) ||
	    (!TAILQ_EMPTY(&sc->vtballoon_pages) &&
	    sc->vtballoon_current_npages != 0),
	    ("%s: bogus page count %d", __func__,
	    sc->vtballoon_current_npages));
}

static void
vtballoon_send_page_frames(struct vtballoon_softc *sc, struct virtqueue *vq,
    int npages)
{
	struct sglist sg;
	struct sglist_seg segs[1];
	void *c;
	int error __diagused;

	sglist_init(&sg, 1, segs);

	error = sglist_append(&sg, sc->vtballoon_page_frames,
	    npages * sizeof(uint32_t));
	KASSERT(error == 0, ("error adding page frames to sglist"));

	error = virtqueue_enqueue(vq, vq, &sg, 1, 0);
	KASSERT(error == 0, ("error enqueuing page frames to virtqueue"));
	virtqueue_notify(vq);

	/*
	 * Inflate and deflate operations are done synchronously. The
	 * interrupt handler will wake us up.
	 *
	 * The virtqueue interrupt filter disables the interrupt when it
	 * sees a completion, so the interrupt must be enabled again before
	 * each sleep.  If a completion arrived while the interrupt was
	 * disabled, virtqueue_enable_intr() returns non-zero and we retry
	 * the dequeue instead of sleeping.
	 */
	VTBALLOON_LOCK(sc);
	while ((c = virtqueue_dequeue(vq, NULL)) == NULL) {
		if (virtqueue_enable_intr(vq) != 0)
			continue;
		msleep(sc, VTBALLOON_MTX(sc), 0, "vtbspf", 0);
	}
	VTBALLOON_UNLOCK(sc);

	KASSERT(c == vq, ("unexpected balloon operation response"));
}

static void
vtballoon_pop(struct vtballoon_softc *sc)
{

	while (!TAILQ_EMPTY(&sc->vtballoon_pages))
		vtballoon_deflate(sc, sc->vtballoon_current_npages);
}

static void
vtballoon_stop(struct vtballoon_softc *sc)
{
	struct virtqueue *vq;
	int last;

	vq = sc->vtballoon_stats_vq;

	virtqueue_disable_intr(sc->vtballoon_inflate_vq);
	virtqueue_disable_intr(sc->vtballoon_deflate_vq);
	if (vq != NULL)
		virtqueue_disable_intr(vq);

	virtio_stop(sc->vtballoon_dev);

	/* Reclaim the statistics buffer the host still holds. */
	if (vq != NULL) {
		last = 0;
		while (virtqueue_drain(vq, &last) != NULL)
			;
	}
}

static vm_page_t
vtballoon_alloc_page(struct vtballoon_softc *sc)
{
	vm_page_t m;

	m = vm_page_alloc_noobj(VM_ALLOC_NODUMP);
	if (m != NULL) {
		/* The statistics read the page count with the lock held. */
		VTBALLOON_LOCK(sc);
		sc->vtballoon_current_npages++;
		VTBALLOON_UNLOCK(sc);
	}

	return (m);
}

static void
vtballoon_free_page(struct vtballoon_softc *sc, vm_page_t m)
{

	vm_page_free(m);
	VTBALLOON_LOCK(sc);
	sc->vtballoon_current_npages--;
	VTBALLOON_UNLOCK(sc);
}

static uint32_t
vtballoon_desired_size(struct vtballoon_softc *sc)
{
	uint32_t desired;

	desired = virtio_read_dev_config_4(sc->vtballoon_dev,
	    offsetof(struct virtio_balloon_config, num_pages));

	if (vtballoon_modern(sc))
		return (desired);
	else
		return (le32toh(desired));
}

static void
vtballoon_update_size(struct vtballoon_softc *sc)
{
	uint32_t npages;

	npages = sc->vtballoon_current_npages;
	if (!vtballoon_modern(sc))
		npages = htole32(npages);

	virtio_write_dev_config_4(sc->vtballoon_dev,
	    offsetof(struct virtio_balloon_config, actual), npages);
}

static int
vtballoon_sleep(struct vtballoon_softc *sc, uint32_t *currentp,
    uint32_t *desiredp)
{
	int rc, timeout;
	uint32_t current, desired;

	rc = 0;
	current = desired = 0;

	VTBALLOON_LOCK(sc);
	for (;;) {
		if (sc->vtballoon_flags & VTBALLOON_FLAG_DETACH) {
			rc = 1;
			break;
		}

		if (sc->vtballoon_flags & VTBALLOON_FLAG_GUEST_LOWMEM)
			break;

		/*
		 * Only follow the host's target after it changed, so that
		 * pages returned to the guest on low memory are not taken
		 * back until the host asks for them again.
		 */
		if ((sc->vtballoon_flags & VTBALLOON_FLAG_WANTSIZE) == 0) {
			msleep(sc, VTBALLOON_MTX(sc), 0, "vtbslp", 0);
			continue;
		}

		/*
		 * Read the host's target together with the balloon size, with
		 * the lock held, and return both to the caller, which must not
		 * read them again.
		 */
		current = sc->vtballoon_current_npages;
		desired = vtballoon_desired_size(sc);
		sc->vtballoon_desired_npages = desired;

		/*
		 * If given, use non-zero timeout on the first time through
		 * the loop. On subsequent times, timeout will be zero so
		 * we will reevaluate the desired size of the balloon and
		 * break out to retry if needed.
		 */
		timeout = sc->vtballoon_timeout;
		sc->vtballoon_timeout = 0;

		if (current > desired)
			break;
		if (current < desired && timeout == 0)
			break;
		if (current == desired)
			sc->vtballoon_flags &= ~VTBALLOON_FLAG_WANTSIZE;

		msleep(sc, VTBALLOON_MTX(sc), 0, "vtbslp", timeout);
	}
	VTBALLOON_UNLOCK(sc);

	*currentp = current;
	*desiredp = desired;

	return (rc);
}

/*
 * Balloon pages are wired and cannot be reclaimed by the page daemon.  If
 * inflating leaves the free page count below the page daemon's target with
 * nothing left to reclaim, the page daemon concludes that the system is out
 * of memory and starts killing processes.  Only take pages that the page
 * daemon can give back: free pages above its target, inactive pages above
 * the inactive queue target, and, while swap space is available, pages in
 * the laundry queue.  If the host asks for more, the balloon stays smaller
 * than the target and inflating is retried later.
 *
 * The page counters are updated concurrently, and the VM system provides
 * no way to read them atomically as a set.  Read each of them exactly once
 * into a local variable and compute the limit from those copies only, so
 * that the result is not derived from values read at different times.
 */
static u_int
vtballoon_inflate_limit(void)
{
	int64_t limit;
	u_int free_count, free_target, inactive, inactive_target, laundry;
	bool swap_full;

	free_count = vm_free_count();
	free_target = vm_cnt.v_free_target;
	inactive = vm_inactive_count();
	inactive_target = vm_cnt.v_inactive_target;
	laundry = vm_laundry_count();
	swap_full = atomic_load_bool(&swap_pager_almost_full);

	limit = (int64_t)free_count - free_target;
	if (inactive > inactive_target)
		limit += inactive - inactive_target;
	if (!swap_full)
		limit += laundry;

	return (limit > 0 ? (u_int)MIN(limit, VTBALLOON_PAGES_PER_REQUEST) : 0);
}

/*
 * With VIRTIO_BALLOON_F_DEFLATE_ON_OOM, the guest may take pages back from
 * the balloon when it needs them, even if the host's target did not change.
 * Release enough pages to bring the free page count back to the page
 * daemon's target, but at least VTBALLOON_LOWMEM_PAGES, and do not inflate
 * again until the host changes the target, as the Linux OOM notifier does.
 * This is best effort: vm_lowmem events are rate limited, so it cannot
 * guarantee that the guest avoids OOM kills.
 */
static bool
vtballoon_guest_lowmem_deflate(struct vtballoon_softc *sc)
{
	uint32_t current, desired, npages, remaining;
	u_int free_count, free_target;

	/*
	 * Take one snapshot of the balloon size and the free page counts
	 * and compute the amount to release from it only.  The balloon size
	 * is changed only by this thread, so it cannot change before it is
	 * used below.
	 */
	VTBALLOON_LOCK(sc);
	if ((sc->vtballoon_flags & VTBALLOON_FLAG_GUEST_LOWMEM) == 0) {
		VTBALLOON_UNLOCK(sc);
		return (false);
	}
	sc->vtballoon_flags &= ~VTBALLOON_FLAG_GUEST_LOWMEM;
	current = sc->vtballoon_current_npages;
	free_count = vm_free_count();
	free_target = vm_cnt.v_free_target;
	VTBALLOON_UNLOCK(sc);

	npages = free_target > free_count ? free_target - free_count : 0;
	npages = MAX(npages, VTBALLOON_LOWMEM_PAGES);
	npages = MIN(npages, current);

	for (remaining = npages; remaining > 0;) {
		uint32_t n;

		n = MIN(remaining, VTBALLOON_PAGES_PER_REQUEST);
		vtballoon_deflate(sc, n);
		vtballoon_update_size(sc);
		remaining -= n;
	}

	/*
	 * Keep following the host only if it wants a smaller balloon.  Read
	 * the host's target and the balloon size together.
	 */
	VTBALLOON_LOCK(sc);
	if (npages != 0) {
		sc->vtballoon_lowmem_deflations++;
		sc->vtballoon_lowmem_pages += npages;
	}
	current = sc->vtballoon_current_npages;
	desired = vtballoon_desired_size(sc);
	sc->vtballoon_desired_npages = desired;
	if (desired < current)
		sc->vtballoon_flags |= VTBALLOON_FLAG_WANTSIZE;
	else
		sc->vtballoon_flags &= ~VTBALLOON_FLAG_WANTSIZE;
	VTBALLOON_UNLOCK(sc);

	return (true);
}

static void
vtballoon_thread(void *xsc)
{
	struct vtballoon_softc *sc;
	uint32_t current, desired;

	sc = xsc;

	for (;;) {
		if (vtballoon_sleep(sc, &current, &desired) != 0)
			break;

		if (vtballoon_guest_lowmem_deflate(sc))
			continue;

		if (desired != current) {
			if (desired > current)
				vtballoon_inflate(sc, desired - current);
			else
				vtballoon_deflate(sc, current - desired);

			vtballoon_update_size(sc);
		}
	}

	kthread_exit();
}

/*
 * The inputs of the statistics.  All of them are collected once, by
 * vtballoon_snapshot(), and every reported value is derived from this
 * structure only, so that no value is computed from counters read at
 * different times.
 */
struct vtballoon_snapshot {
	u_int		page_count;
	u_int		free_count;
	u_int		free_target;
	u_int		inactive_count;
	u_int		inactive_target;
	uint32_t	balloon_npages;
	uint64_t	swap_in;
	uint64_t	swap_out;
	uint64_t	io_faults;
	uint64_t	faults;
};

/*
 * Collect the inputs of the statistics.  The softc lock must be held, so
 * that the balloon size is read with the lock held, as the thread updates
 * it.  The VM counters are updated concurrently by other CPUs and no lock
 * protects them as a set, so the snapshot is only as consistent as reading
 * each of them once, back to back, allows.  The per-CPU counters (the
 * fault and swap counts) are summed over all CPUs without stopping them, so
 * a count can lag the others by the updates that happen during the read.
 *
 * Every page fault is counted in v_vm_faults and, if it needs I/O, also
 * in v_io_faults after that.  Reading v_io_faults before v_vm_faults means
 * the fault count can only have grown relative to the I/O fault count.
 */
static void
vtballoon_snapshot(struct vtballoon_softc *sc, struct vtballoon_snapshot *ss)
{

	VTBALLOON_LOCK_ASSERT(sc);

	ss->balloon_npages = sc->vtballoon_current_npages;
	ss->page_count = vm_cnt.v_page_count;
	ss->free_count = vm_free_count();
	ss->free_target = vm_cnt.v_free_target;
	ss->inactive_count = vm_inactive_count();
	ss->inactive_target = vm_cnt.v_inactive_target;
	ss->swap_in = VM_CNT_FETCH(v_swappgsin);
	ss->swap_out = VM_CNT_FETCH(v_swappgsout);
	ss->io_faults = VM_CNT_FETCH(v_io_faults);
	ss->faults = VM_CNT_FETCH(v_vm_faults);
}

static void
vtballoon_set_stat(struct vtballoon_softc *sc, int idx, uint16_t tag,
    uint64_t val)
{
	struct virtio_balloon_stat *stat;

	stat = &sc->vtballoon_stats[idx];

	/* The legacy interface uses the guest's native byte order. */
	if (vtballoon_modern(sc)) {
		stat->tag = htole16(tag);
		stat->val = htole64(val);
	} else {
		stat->tag = tag;
		stat->val = val;
	}
}

/*
 * Fill in the statistics buffer and return the number of entries.  The
 * same set of statistics must be reported every time.  ptoa() does not
 * widen its argument, so page counts are converted to 64 bits first.  The
 * softc lock must be held.
 */
static int
vtballoon_update_stats(struct vtballoon_softc *sc)
{
	struct vtballoon_snapshot ss;
	uint64_t available, total;
	int idx;

	vtballoon_snapshot(sc, &ss);
	idx = 0;

	/*
	 * As on Linux, pages held by the balloon are not part of the
	 * guest's memory unless the guest may take them back under memory
	 * pressure.
	 */
	total = ss.page_count;
	if ((sc->vtballoon_features & VIRTIO_BALLOON_F_DEFLATE_ON_OOM) == 0)
		total -= MIN(total, ss.balloon_npages);

	/*
	 * Estimate how much memory could be used without pushing the guest
	 * below the page daemon's free and inactive queue targets.  This only
	 * uses the generic VM counters; reclaimable caches owned by other
	 * subsystems, such as the ZFS ARC, are not included.
	 */
	available = 0;
	if (ss.free_count > ss.free_target)
		available += ss.free_count - ss.free_target;
	if (ss.inactive_count > ss.inactive_target)
		available += ss.inactive_count - ss.inactive_target;

	vtballoon_set_stat(sc, idx++, VIRTIO_BALLOON_S_SWAP_IN,
	    ptoa(ss.swap_in));
	vtballoon_set_stat(sc, idx++, VIRTIO_BALLOON_S_SWAP_OUT,
	    ptoa(ss.swap_out));
	/*
	 * FreeBSD counts all page faults, and those that required I/O.
	 * Report the faults resolved without I/O as minor faults, as the
	 * specification describes them; Linux reports all faults instead.
	 * The counters are summed without stopping the other CPUs, so clamp.
	 */
	vtballoon_set_stat(sc, idx++, VIRTIO_BALLOON_S_MAJFLT, ss.io_faults);
	vtballoon_set_stat(sc, idx++, VIRTIO_BALLOON_S_MINFLT,
	    ss.faults > ss.io_faults ? ss.faults - ss.io_faults : 0);
	vtballoon_set_stat(sc, idx++, VIRTIO_BALLOON_S_MEMFREE,
	    ptoa((uint64_t)ss.free_count));
	vtballoon_set_stat(sc, idx++, VIRTIO_BALLOON_S_MEMTOT, ptoa(total));
	vtballoon_set_stat(sc, idx++, VIRTIO_BALLOON_S_AVAIL,
	    ptoa(available));
	/*
	 * There is no generic counter for clean, easily reclaimable cache
	 * pages; the inactive queue is the closest approximation.  It also
	 * holds anonymous pages, as there is no file/anonymous split.
	 */
	vtballoon_set_stat(sc, idx++, VIRTIO_BALLOON_S_CACHES,
	    ptoa((uint64_t)ss.inactive_count));

	KASSERT(idx <= VIRTIO_BALLOON_S_NR, ("%s: too many stats", __func__));

	return (idx);
}

/*
 * Fill in the statistics buffer and make it available to the host.  The
 * stats virtqueue never holds more than this one buffer.
 */
static void
vtballoon_stats_enqueue(struct vtballoon_softc *sc)
{
	struct sglist sg;
	struct sglist_seg segs[2];
	int nstats, error __diagused;

	VTBALLOON_LOCK_ASSERT(sc);

	nstats = vtballoon_update_stats(sc);

	/* The buffer is in the softc and might cross a page boundary. */
	sglist_init(&sg, nitems(segs), segs);
	error = sglist_append(&sg, sc->vtballoon_stats,
	    nstats * sizeof(struct virtio_balloon_stat));
	KASSERT(error == 0, ("error adding stats to sglist"));

	error = virtqueue_enqueue(sc->vtballoon_stats_vq, sc, &sg,
	    sg.sg_nseg, 0);
	KASSERT(error == 0, ("error enqueuing stats to virtqueue"));
}

/*
 * Called from the page daemon when this guest is short of free pages.
 * Let the balloon thread return some pages to the VM system.
 */
static void
vtballoon_guest_lowmem(void *arg, int flags)
{
	struct vtballoon_softc *sc;

	sc = arg;

	if ((flags & VM_LOW_PAGES) == 0)
		return;

	VTBALLOON_LOCK(sc);
	sc->vtballoon_flags |= VTBALLOON_FLAG_GUEST_LOWMEM;
	wakeup_one(sc);
	VTBALLOON_UNLOCK(sc);
}

static void
vtballoon_setup_sysctl(struct vtballoon_softc *sc)
{
	device_t dev;
	struct sysctl_ctx_list *ctx;
	struct sysctl_oid *tree;
	struct sysctl_oid_list *child;

	dev = sc->vtballoon_dev;
	ctx = device_get_sysctl_ctx(dev);
	tree = device_get_sysctl_tree(dev);
	child = SYSCTL_CHILDREN(tree);

	SYSCTL_ADD_UINT(ctx, child, OID_AUTO, "desired",
	    CTLFLAG_RD, &sc->vtballoon_desired_npages, sizeof(uint32_t),
	    "Desired balloon size in pages");

	SYSCTL_ADD_UINT(ctx, child, OID_AUTO, "current",
	    CTLFLAG_RD, &sc->vtballoon_current_npages, sizeof(uint32_t),
	    "Current balloon size in pages");

	SYSCTL_ADD_U64(ctx, child, OID_AUTO, "guest_lowmem_deflations",
	    CTLFLAG_RD, &sc->vtballoon_lowmem_deflations, 0,
	    "Number of deflations due to guest low memory");

	SYSCTL_ADD_U64(ctx, child, OID_AUTO, "guest_lowmem_pages_freed",
	    CTLFLAG_RD, &sc->vtballoon_lowmem_pages, 0,
	    "Pages returned to the guest due to guest low memory");
}
