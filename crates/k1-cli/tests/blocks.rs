//! A function whose code has an owned block, with the heap that the step in `lib/native/owning/memory.hthr`
//! puts in, linked into a C program. What it returns is proved. This checks that all of it fits together:
//! `heather build` takes such code as any other, and the block lies in the room that C hands over.
use std::{fs, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

const CALLS: &str = r#"#include <string.h>
#include "squares.h"
static uint64_t room[2048];
static struct square_through_block_result ask(uint64_t n, uint64_t k) {
    memset(room, 0xA5, sizeof room);
    return square_through_block(room, 2048, n, k);
}
int main(void) {
    struct square_through_block_result r = ask(600, 599);
    if (r.way != square_through_block_is || r.value != 599 * 599) return 1;
    /* The first page is the heap's own, and then comes the block. */
    for (uint64_t i = 0; i < 600; i++) if (room[512 + i] != i * i) return 2;
    if (ask(10, 10).way != square_through_block_none || ask(0, 0).way != square_through_block_none) return 3;
    /* Three pages are free. */
    r = ask(1536, 1535);
    if (r.way != square_through_block_is || r.value != 1535 * 1535) return 4;
    if (ask(1537, 0).way != square_through_block_ran_out || ask(UINT64_MAX, 1).way != square_through_block_ran_out) return 5;
    return 0;
}
"#;

/// The memory only knows words. C sees arrays of 1000 and one items there, and what is behind the last one in its word is as it was.
const PACKED: &str = r#"#include <string.h>
#include "bytes.h"
static uint64_t room[2048];
#define CHECK(bits, code) do { \
    enum { per_page = 4096 / (bits / 8) }; \
    memset(room, 0xA5, sizeof room); \
    struct through_##bits##_result r = through_##bits(room, 2048, 1001, 1000, 7); \
    if (r.way != through_##bits##_Some || r.value != (uint##bits##_t)1007) return code; \
    /* The first page is the heap's own, and then comes the block. */ \
    const uint##bits##_t *items = (const uint##bits##_t *)(const void *)(room + 512); \
    for (int i = 0; i < 1001; i++) if (items[i] != (uint##bits##_t)(7 + i)) return code + 1; \
    if (items[1001] != (uint##bits##_t)0xA5A5A5A5) return code + 2; \
    /* Three pages are free. */ \
    if (through_##bits(room, 2048, 3 * per_page, 5, 1).way != through_##bits##_Some) return code + 3; \
    if (through_##bits(room, 2048, 3 * per_page + 1, 5, 1).way != through_##bits##_None) return code + 4; \
    if (through_##bits(room, 2048, UINT64_MAX, 5, 1).way != through_##bits##_None) return code + 5; \
} while (0)
int main(void) {
    CHECK(8, 10);
    CHECK(16, 20);
    CHECK(32, 30);
    return 0;
}
"#;

/// Any run of bytes in a room of words, for a routine that is written for a list of bytes. What isn't in the room isn't read.
const RUNS: &str = r#"#include <string.h>
#include "runs.h"
int main(void) {
    uint64_t words[24];
    unsigned char bytes[sizeof words];
    for (unsigned i = 0; i < sizeof bytes; i++) bytes[i] = (unsigned char)(i * i + i / 8);
    memcpy(words, bytes, sizeof words);
    for (unsigned length = 0; length <= 24; length += 6)
        for (unsigned start = 0; start < 200; start++)
            for (unsigned n = 0; n < 200; n++) {
                uint8_t check = 0;
                if (start + n <= 8 * length) for (unsigned i = start; i < start + n; i++) check ^= bytes[i];
                if (check_bytes(words, length, start, n) != check) return 1;
            }
    return check_bytes(words, 24, UINT64_MAX, 2) || check_bytes(words, 24, 1, UINT64_MAX);
}
"#;

/// Builds `functions` of the example `source` as `name.o`, and runs `program` with it.
fn runs_with_c(source: &str, functions: &[&str], name: &str, program: &str) {
    let dir = std::env::temp_dir().join(format!("heather-blocks-{name}-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let run = |program: &str, args: &[&str]| {
        let out = Command::new(program).args(args).current_dir(&dir).output().unwrap();
        assert!(out.status.success(), "{program} {args:?}: {}\n{}{}", out.status, String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    };
    let (source, lib, cache) = (format!("{ROOT}/lib/native/{source}"), format!("{ROOT}/lib"), format!("{ROOT}/target/k1-cache"));
    let (object, header) = (format!("{name}.o"), format!("{name}.h"));
    let mut args = vec!["build", &source, "--root", &lib, "--cache", &cache, "--obj", &object, "--header", &header];
    for function in functions { args.extend(["--export", function]) }
    run(env!("CARGO_BIN_EXE_heather"), &args);
    fs::write(dir.join("calls.c"), program).unwrap();
    run("cc", &["-Wall", "-Werror", "calls.c", &object, "-o", "calls"]);
    run("./calls", &[]);
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_block_lies_in_the_room_that_c_gives() { runs_with_c("owning/examples/squares_in_memory.hthr", &["square_through_block"], "squares", CALLS) }

#[test]
fn small_items_lie_packed_as_in_c() { runs_with_c("owning/examples/bytes_in_memory.hthr", &["through_8", "through_16", "through_32"], "bytes", PACKED) }

#[test]
fn a_run_of_bytes_in_a_room_of_words() { runs_with_c("examples/packed_room.hthr", &["check_bytes"], "runs", RUNS) }
