#pragma once
#include <stdint.h>
struct bubble_pass_result { uint32_t *items; uint64_t length; };
struct bubble_pass_result bubble_pass(uint32_t *xs, uint64_t xs_length, uint64_t n);
