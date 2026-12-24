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

#[test]
fn a_block_lies_in_the_room_that_c_gives() {
    let dir = std::env::temp_dir().join(format!("heather-blocks-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let run = |program: &str, args: &[&str]| {
        let out = Command::new(program).args(args).current_dir(&dir).output().unwrap();
        assert!(out.status.success(), "{program} {args:?}: {}\n{}{}", out.status, String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    };
    let (source, lib, cache) = (format!("{ROOT}/lib/native/owning/examples/squares_in_memory.hthr"), format!("{ROOT}/lib"), format!("{ROOT}/target/k1-cache"));
    run(env!("CARGO_BIN_EXE_heather"), &["build", &source, "--root", &lib, "--cache", &cache, "--export", "square_through_block", "--obj", "squares.o", "--header", "squares.h"]);
    fs::write(dir.join("calls.c"), CALLS).unwrap();
    run("cc", &["-Wall", "-Werror", "calls.c", "squares.o", "-o", "calls"]);
    run("./calls", &[]);
    fs::remove_dir_all(&dir).unwrap();
}
