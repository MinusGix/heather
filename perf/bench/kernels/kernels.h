#include <stdint.h>

// Same ABI at the measurement boundary. Keep C in a separate translation
// unit so the timing loop cannot fold repeated calls or specialize kernels.
typedef uint64_t distance_fn(const uint8_t *, uint64_t, const uint8_t *, uint64_t);
typedef void masks_fn(uint64_t *, uint64_t, const uint8_t *, uint64_t);
typedef uint64_t scan_fn(const uint64_t *, uint64_t, const uint8_t *, uint64_t, uint64_t);
typedef uint32_t crc_fn(uint32_t, const uint8_t *, uint64_t);
typedef void table_fn(uint32_t *, uint64_t);
typedef uint32_t update_fn(const uint32_t *, uint64_t, const uint8_t *, uint64_t, uint32_t);

extern distance_fn opt_distance, plain_distance, c_distance, c_distance_carry, opt_row, c_row;
extern masks_fn opt_masks, plain_masks, c_masks;
extern scan_fn opt_scan, plain_scan, c_scan, c_scan_fixed, c_scan_keep, c_scan_carry;
extern crc_fn opt_crc32, plain_crc32, c_crc32;
extern table_fn opt_crc_table, plain_crc_table, c_crc_table;
extern update_fn opt_crc_update, plain_crc_update, c_crc_update;
