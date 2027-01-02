unsigned mix(unsigned x, unsigned y) {
    unsigned z = x + 1;
    if (x < y)
        z = z + y;
    return z;
}
