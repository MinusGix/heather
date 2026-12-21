#include <stdio.h>
#include "sum.h"

int main(void) {
    const uint64_t xs[] = {10, 20, 12};
    uint64_t total = sum(xs, 3);
    printf("sum = %llu\n", (unsigned long long)total);
    return total != 42;
}
