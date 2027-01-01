/* Used with the same inline definitions and the same list generator
   as client.c. Only orders that initialize both fields before use are
   executed. Observe each slot without following the changed links. */
typedef void (*operation)(struct uv__queue*, struct uv__queue*);

static void compare_order(operation move, unsigned len, unsigned mask,
                          unsigned* agreed, unsigned* different) {
  struct uv__queue h;
  struct uv__queue n;
  prepare(&h, len);
  move(&h, &n);
  check(intact(mask));
  if (ring(&h, 0, 0) && ring(&n, 0, len))
    agreed[len]++;
  else
    different[len]++;
}

static void visit(operation move, unsigned len, unsigned mask,
                  unsigned* agreed, unsigned* different) {
  unsigned i;
  compare_order(move, len, mask, agreed, different);
  for (i = 0; i < count; i++) {
    if (!(mask & (1u << i))) {
      order[len] = &nodes[i].link;
      visit(move, len + 1, mask | (1u << i), agreed, different);
    }
  }
}

static void one(const char* id, operation move) {
  unsigned agreed[count + 1] = {0};
  unsigned different[count + 1] = {0};
  unsigned i;
  visit(move, 0, 0, agreed, different);
  printf("%s", id);
  for (i = 0; i <= count; i++)
    printf(" %u %u", agreed[i], different[i]);
  printf("\n");
}
