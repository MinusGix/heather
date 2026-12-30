/* Native evidence about one Linux x86-64 loader and glibc pair.
   Compare the getter result, the relocated word and the thread block.
   All threads stay alive until every one has checked its own slot. */
#define _GNU_SOURCE
#include <asm/prctl.h>
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

enum { COUNT = 4 };
struct observation {
    uintptr_t slot;
    uintptr_t base;
    int observed;
};
static struct observation data[COUNT];
static pthread_barrier_t phase;
static uintptr_t displacement;
static int *(*volatile lookup)(void) = __errno_location;

static void check(int yes) {
    if (!yes) abort();
}

static void wait_for_all(void) {
    int status = pthread_barrier_wait(&phase);
    check(status == 0 || status == PTHREAD_BARRIER_SERIAL_THREAD);
}

static void *observe(void *arg) {
    struct observation *row = arg;
    uintptr_t fs = 0, self;
    check(!syscall(SYS_arch_prctl, ARCH_GET_FS, &fs));
    __asm__ volatile ("movq %%fs:0, %0" : "=r"(self));
    check(fs == self);
    int *p = lookup();
    check(p == &errno && (uintptr_t)p == self + displacement);
    row->base = fs;
    row->slot = (uintptr_t)p;
    *p = 100 + (int)(row - data);
    wait_for_all();
    int *again = lookup();
    row->observed = *again;
    check(again == p && row->observed == 100 + (int)(row - data));
    wait_for_all();
    return NULL;
}

int main(void) {
    Dl_info info;
    check(dladdr((void *)lookup, &info) != 0);
    uintptr_t base = (uintptr_t)info.dli_fbase;
    check((uintptr_t)lookup - base == GETTER_VA);
    /* These constants come from the measured DSO. The driver checks
       the relocation type and section before compiling this probe. */
    memcpy(&displacement, (const void *)(base + OFFSET_VA), sizeof displacement);
    check(!pthread_barrier_init(&phase, NULL, COUNT));
    pthread_t workers[COUNT];
    for (int i = 0; i < COUNT; ++i)
        check(!pthread_create(&workers[i], NULL, observe, data + i));
    for (int i = 0; i < COUNT; ++i)
        check(!pthread_join(workers[i], NULL));
    check(!pthread_barrier_destroy(&phase));
    puts(info.dli_fname);
    printf("displacement %" PRIxPTR "\n", displacement);
    for (int i = 0; i < COUNT; ++i) {
        for (int j = 0; j < i; ++j)
            check(data[i].slot != data[j].slot && data[i].base != data[j].base);
        printf("thread %d value %d\n", i, data[i].observed);
    }
    return 0;
}
