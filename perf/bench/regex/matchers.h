#pragma once
#include <cstdint>
#include <iterator>
#include <string_view>

#include "layout.h"

using Bytes = const uint8_t *;
inline Bytes bytes(std::string_view input) {
    return reinterpret_cast<Bytes>(input.data());
}

extern "C" {
uint64_t regex_run(const uint64_t *, uint64_t, const uint64_t *, uint64_t, Bytes, uint64_t);
uint64_t regex_stop(const uint64_t *, uint64_t, const uint64_t *, uint64_t, uint64_t, Bytes, uint64_t);
uint64_t regex_scan_stop(const uint64_t *, uint64_t, const uint64_t *, uint64_t, uint64_t, Bytes, uint64_t);
uint64_t ident_run(Bytes, uint64_t);
uint64_t ident_scan(Bytes, uint64_t);
uint64_t hex_run(Bytes, uint64_t);
uint64_t fast_scan(Bytes, uint64_t);
}

inline uint64_t ident_generic(Bytes s, uint64_t n) {
    return regex_run(ident_classes, std::size(ident_classes),
                     ident_flat, std::size(ident_flat), s, n);
}

// The generic routines that stop at the table's stop offset.
inline uint64_t ident_generic_stop(Bytes s, uint64_t n) {
    return regex_stop(ident_classes, std::size(ident_classes),
                      ident_flat, std::size(ident_flat), ident_dead, s, n);
}

inline uint64_t ident_generic_scan(Bytes s, uint64_t n) {
    return regex_scan_stop(ident_classes, std::size(ident_classes),
                           ident_flat, std::size(ident_flat), ident_dead, s, n);
}

inline uint64_t refname_stop(Bytes s, uint64_t n) {
    return regex_stop(refname_classes, std::size(refname_classes),
                      refname_flat, std::size(refname_flat), refname_dead, s, n);
}

inline uint64_t refname_run(Bytes s, uint64_t n) {
    return regex_run(refname_classes, std::size(refname_classes),
                     refname_flat, std::size(refname_flat), s, n);
}
