#pragma once
#include <stdint.h>
struct add_big_result { uint64_t first; };
struct add_big_result add_big(uint64_t *xs, uint64_t xs_length, const uint64_t *ys, uint64_t ys_length, uint64_t n);
