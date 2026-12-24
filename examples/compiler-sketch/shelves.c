// What `Shelves` (lib/std/memory/heap/shelves.hthr) asks of Linux, tried in C.
//
//     cc -O2 -o shelves examples/compiler-sketch/shelves.c && ./shelves
//
// The heap and the places are the program's own memory from the beginning. Pages in random order
// go to a place, are used there, and come back to other pages. Each word is checked on the way.
//
//     ./shelves keep       leaves out the new pages for a place at the end (`done`)
//     ./shelves refuse     moves pages until Linux says no, and looks at what is left of both.
//                          Then it lowers its own limit of addresses. After that, a refused move
//                          leaves nothing at the place where the page should go
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
#ifndef MREMAP_DONTUNMAP
#define MREMAP_DONTUNMAP 4
#endif

typedef unsigned long word;
enum { PAGE = 4096, WORDS = 512, COUNT = 256, LAST = 7 };

static word heap[COUNT][WORDS] __attribute__((aligned(PAGE)));
static word places[2 * COUNT * (LAST + 1)][WORDS] __attribute__((aligned(PAGE)));

static void stop(const char *what) { printf("%s: %s\n", what, strerror(errno)); exit(1); }

static void move(word *from, word *to) {
    if (mremap(from, PAGE, PAGE, MREMAP_MAYMOVE | MREMAP_FIXED | MREMAP_DONTUNMAP, to) != to) stop("mremap");
}

static void fresh(word *first, long pages) {
    if (mmap(first, pages * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED | MAP_NORESERVE, -1, 0) != first) stop("mmap");
}

// How many pieces of address space the program has. Linux allows 65,530.
static int pieces(void) {
    FILE *f = fopen("/proc/self/maps", "r");
    int n = 0, c;
    while ((c = fgetc(f)) != EOF) n += c == '\n';
    fclose(f);
    return n;
}

static long kilobytes(void) {
    FILE *f = fopen("/proc/self/statm", "r");
    long all, here;
    if (fscanf(f, "%ld %ld", &all, &here) != 2) stop("statm");
    fclose(f);
    return here * (PAGE / 1024);
}

// The same place as `size_for` and `Spot::page` say.
static long place(long k) {
    long pages = 2, many = COUNT, row = 0;
    while (pages < k) pages += pages, many >>= 1, row += 2 * COUNT;
    return row + rand() % many * pages;
}

// May the program use this page? With what it may do already, `mprotect` changes nothing.
static int is_there(word *page) { return mprotect(page, PAGE, PROT_READ | PROT_WRITE) == 0; }

static int refuse(void) {
    enum { MANY = 65530 };
    word *all = mmap(0, 4L * MANY * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (all == MAP_FAILED) stop("mmap");
    int moved = 0, refused = 0, first = 0, second = 0, there = 0;
    for (long i = 0; i < MANY && refused < 1000; i++) {
        word *from = all + 4 * i * WORDS, *to = from + 2 * WORDS;
        *from = 7, *to = 9;
        if (mremap(from, PAGE, PAGE, MREMAP_MAYMOVE | MREMAP_FIXED | MREMAP_DONTUNMAP, to) == to) moved++;
        else refused++, there += is_there(to), first += *from == 7, second += *to == 9;
    }
    printf("%d moves, then %d were refused: %s\n", moved, refused, strerror(errno));
    printf("the page to move was as before %d times, and the other one %d times. `mprotect` knew it %d times\n", first, second, there);
    if (munmap(all, 4L * MANY * PAGE)) stop("munmap");

    word *from = heap[0], *to = places[0];
    *from = 7, *to = 9;
    struct rlimit low = { 1 << 20, RLIM_INFINITY }, high = { RLIM_INFINITY, RLIM_INFINITY };
    if (setrlimit(RLIMIT_AS, &low)) stop("setrlimit");
    int no = mremap(from, PAGE, PAGE, MREMAP_MAYMOVE | MREMAP_FIXED | MREMAP_DONTUNMAP, to) != to;
    printf("with a lower limit: refused %d, the page to move holds %lu, the other one is there: %d\n", no, *from, is_there(to));
    if (setrlimit(RLIMIT_AS, &high)) stop("setrlimit");
    fresh(to, 1);
    printf("after a fresh page: %d, and it holds %lu\n", is_there(to), *to);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "refuse")) return refuse();
    printf("at the beginning:   %d pieces, %ld KiB\n", pieces(), kilobytes());
    memset(heap, 1, sizeof heap);
    printf("the heap is used:   %d pieces, %ld KiB\n", pieces(), kilobytes());

    move(heap[5], places[7]);
    if (places[7][3] != 0x0101010101010101 || heap[5][3] != 0) stop("the words did not go along, or no zeros stayed");
    heap[5][3] = 1;
    move(places[7], heap[5]);
    fresh(places[7], 1);

    long moves = 0, out = 0, back = 0;
    int order[COUNT];
    for (int i = 0; i < COUNT; i++) order[i] = i;
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (int round = 0; round < 2000; round++) {
        long k = 2 + rand() % (COUNT / 2), at = place(k);
        for (int half = 0; half < 2; half++) {
            for (int i = 0; i < k; i++) {
                int j = i + rand() % (COUNT - i), t = order[i];
                order[i] = order[j], order[j] = t;
            }
            for (int i = 0; i < k; i++) {
                if (half == 0) move(heap[order[i]], places[at + i]);
                else move(places[at + i], heap[order[i]]);
            }
            moves += k;
            if (half == 0) for (int i = 0; i < k * WORDS; i++) places[at][i] = round + i;
            else for (int i = 0; i < k * WORDS; i++) if (heap[order[i / WORDS]][i % WORDS] != (word)(round + i)) stop("a word is wrong");
            if (half == 1 && argc < 2) fresh(places[at], k);
            if (round % 50 == 0) {
                int n = pieces();
                if (half == 0 && n > out) out = n;
                if (half == 1 && n > back) back = n;
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &b);
    printf("%ld moves, %.1f us each with all around them\n", moves, ((b.tv_sec - a.tv_sec) * 1e6 + (b.tv_nsec - a.tv_nsec) / 1e3) / moves);
    printf("while pages are away: at most %ld pieces. After they are back: at most %ld\n", out, back);
    printf("at the end:         %d pieces, %ld KiB\n", pieces(), kilobytes());
}
