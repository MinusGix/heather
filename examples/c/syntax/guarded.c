static inline unsigned smaller(unsigned high, unsigned max) {
    if (high == 0 || max == 0)
        return 0;

    return high < max ? high : max;
}
