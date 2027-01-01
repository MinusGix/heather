/* Exercise the actual inline functions. Never follow a possibly broken
   link. Compare each link directly to its expected address instead. */
#include <stdio.h>
#include <stdlib.h>
#include "uv.h"
#include "queue.h"

void via_library(struct uv__queue* h, struct uv__queue* n) {
  uv__queue_move(h, n);
}

/* Detach before reconnecting the two ends. Neither end is the head,
   although they can both be the same element. */
void detach_first(struct uv__queue* h, struct uv__queue* n) {
  if (uv__queue_empty(h))
    uv__queue_init(n);
  else {
    n->next = h->next;
    n->prev = h->prev;
    uv__queue_init(h);
    n->next->prev = n;
    n->prev->next = n;
  }
}

/* A tempting change to the empty test. */
void equal_links(struct uv__queue* h, struct uv__queue* n) {
  if (h->next == h->prev)
    uv__queue_init(n);
  else
    uv__queue_split(h, h->next, n);
}

enum { count = 7 };
struct item {
  unsigned left;
  struct uv__queue link;
  unsigned right;
};

static struct item nodes[count];
static struct uv__queue* order[count];
static unsigned cases, splits, wrong, short_count, removes;

static void prepare(struct uv__queue* h, unsigned len) {
  unsigned i;
  uv__queue_init(h);
  for (i = 0; i < count; i++) {
    nodes[i].left = 23 + i;
    uv__queue_init(&nodes[i].link);
    nodes[i].right = 42 - i;
  }
  for (i = 0; i < len; i++)
    uv__queue_insert_tail(h, order[i]);
}

static int intact(unsigned mask) {
  unsigned i;
  for (i = 0; i < count; i++) {
    struct uv__queue* q = &nodes[i].link;
    if (nodes[i].left != 23 + i || nodes[i].right != 42 - i)
      return 0;
    if (!(mask & (1u << i)) && (q->next != q || q->prev != q))
      return 0;
  }
  return 1;
}

static int ring(struct uv__queue* h, unsigned start, unsigned end) {
  unsigned i;
  if (h->next != (start == end ? h : order[start]) ||
      h->prev != (start == end ? h : order[end - 1]))
    return 0;
  for (i = start; i < end; i++) {
    struct uv__queue* q = order[i];
    if (q->prev != (i == start ? h : order[i - 1]) ||
        q->next != (i + 1 == end ? h : order[i + 1]))
      return 0;
  }
  return 1;
}

static void check(int passed) {
  if (!passed)
    abort();
}

static void trial(unsigned len, unsigned mask) {
  struct uv__queue h;
  struct uv__queue n;
  unsigned i;
  int ok;

  prepare(&h, len);
  check(ring(&h, 0, len));
  via_library(&h, &n);
  check(ring(&h, 0, 0) && ring(&n, 0, len) && intact(mask));
  for (i = 0; i < len; i++) {
    check(!uv__queue_empty(&n) && uv__queue_head(&n) == order[i]);
    uv__queue_remove(order[i]);
    check(ring(&n, i + 1, len) && intact(mask));
    removes++;
  }
  check(uv__queue_empty(&n));

  prepare(&h, len);
  detach_first(&h, &n);
  check(ring(&h, 0, 0) && ring(&n, 0, len) && intact(mask));

  prepare(&h, len);
  equal_links(&h, &n);
  ok = ring(&h, 0, 0) && ring(&n, 0, len);
  check(ok == (len != 1));
  if (!ok) {
    check(ring(&h, 0, len) && ring(&n, 0, 0));
    wrong++;
  }
  check(intact(mask));

  for (i = 0; i < len; i++) {
    prepare(&h, len);
    uv__queue_split(&h, order[i], &n);
    check(ring(&h, 0, i) && ring(&n, i, len));
    uv__queue_add(&h, &n);
    check(ring(&h, 0, len) && intact(mask));
    splits++;
  }
  if (len == 1)
    short_count++;
  cases++;
}

static void enumerate(unsigned len, unsigned mask) {
  unsigned i;
  trial(len, mask);
  for (i = 0; i < count; i++) {
    if (!(mask & (1u << i))) {
      order[len] = &nodes[i].link;
      enumerate(len + 1, mask | (1u << i));
    }
  }
}

int main(void) {
  enumerate(0, 0);
  printf("queues %u splits %u removals %u singletons %u differences %u\n",
         cases, splits, removes, short_count, wrong);
  return 0;
}
