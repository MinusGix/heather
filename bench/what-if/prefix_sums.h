#pragma once
#include <stdint.h>
struct prefix_sums_result { uint32_t *items; uint64_t length; };
struct prefix_sums_result prefix_sums(uint32_t *xs, uint64_t xs_length, uint64_t n);
