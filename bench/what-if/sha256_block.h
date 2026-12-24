#pragma once
#include <stdint.h>
struct sha256_block_result { uint32_t *items; uint64_t length; };
struct sha256_block_result sha256_block(uint32_t *state, uint64_t state_length, uint32_t *words, uint64_t words_length, const uint32_t *ks, uint64_t ks_length);
