/* With ordinary signed arithmetic, the first expression is undefined
   at INT_MAX. The other three functions have total C semantics. */
int has_successor(int x) {
    return x + 1 > x;
}

int lesser(int x, int y) {
    return x < y ? x : y;
}

unsigned mix(unsigned x, unsigned y) {
    return (x ^ y) + 0x80000000u;
}

int guarded(int x) {
    return x <= 0 || -x < 0;
}
