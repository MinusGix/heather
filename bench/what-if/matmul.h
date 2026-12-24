#pragma once
#include <stdint.h>
struct matmul_32_result { uint32_t *items; uint64_t length; };
struct matmul_32_result matmul_32(uint32_t *to, uint64_t to_length, const uint32_t *a, uint64_t a_length, const uint32_t *b, uint64_t b_length);
