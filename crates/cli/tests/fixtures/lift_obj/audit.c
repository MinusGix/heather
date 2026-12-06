/* A gcc -O2 object for `heather audit-obj` (crates/cli/tests/native_lift_obj.rs):
 * leaves and loops the model lifts (two of them with Mode 1 proofs beside
 * this file), and functions it does not: SSE, a call through the PLT, a call
 * to another function of the object, a 64-bit IMUL from memory, and a table
 * read RIP-relative. audit_gcc13.s is GCC 13's code for it, for machines
 * without GCC 13. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
uint64_t mix(uint64_t a, uint64_t b) { return (a ^ b) - (a & b); }
uint64_t max_u64(uint64_t a, uint64_t b) { return a > b ? a : b; }
uint64_t sum_bytes(const uint8_t *p, size_t n) { uint64_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }
size_t first_index(const uint8_t *p, size_t n, uint8_t c) { size_t i = 0; while (i < n && p[i] != c) i++; return i; }
double scale(double x, double k) { return x * k; }
size_t call_strlen(const char *s) { return strlen(s) + 1; }
__attribute__((noinline)) static uint64_t helper(uint64_t x) { return x * 3 + 1; }
uint64_t uses_helper(uint64_t x) { return helper(x) ^ helper(x + 1); }
uint64_t keep_regs(uint64_t *a, uint64_t n) { uint64_t s = 0; for (uint64_t i = 0; i < n; i++) { s += a[i] * a[n - 1 - i]; } return s; }
int classify(int k) { switch (k) { case 0: return 10; case 1: return 22; case 2: return 31; case 3: return 47; case 4: return 5; case 5: return 61; default: return -1; } }
