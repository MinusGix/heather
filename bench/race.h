/* What each `case.c` says about its program, and what `race.c` gives it.
 * One executable has one version of the program: Heather's, C's or Rust's. */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* Sizes for data that fits in the first cache, in the second, and in neither.
 * 0 leaves one out. */
extern const size_t sizes[3];
/* A small size, where each instruction is counted. */
extern const size_t counted;

void prepare(size_t n);  /* Make the input. It is the same for each version. */
void reset(void);        /* Undo what the last run changed. This isn't timed. */
void run(void);          /* The program. */
size_t items(void);      /* How many items one run goes through. */
uint64_t answer(void);   /* What came out, as one number. */

/* Memory that ends where a page ends that can't be read. It has no zero
 * pages, and the next `prepare` frees it. */
void *room(size_t bytes);
/* The next number of a fixed random series. `prepare` starts it again. */
uint64_t next(void);
uint64_t digest(const void *bytes, size_t n);

/* `HEATHER` is the header of Heather's version, which passes a buffer as a
 * pointer and a length. `FORM_…` says which form of the program compiled. */
#ifdef HEATHER
#include HEATHER
#endif
