---
title: Opening the cache can fail while another version of the checker deletes its folder
status: open
labels: [bug,caching]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

`folder::tests::nobody_loses_a_folder_that_they_hold` in `crates/k1-modules` failed once in about ten runs on 2026-12-24, on a busy machine:

    crates/k1-modules/src/folder.rs:268: called `Result::unwrap()` on an `Err` value: Os { code: 17, kind: AlreadyExists }

## Cause

Not checked, only read from the code. `hold` begins with `fs::create_dir_all(dir)?`. If the folder is there when that tries to make it, and `delete` removes it before `create_dir_all` looks whether it is a folder,
the answer is `AlreadyExists`. `hold` has a loop for a folder that is deleted meanwhile, but this error leaves it.

So a check can fail in the same way, if another version of the checker cleans the cache at that moment.

## Done when

`hold` tries again after this error, and the test passes some thousand times in a row.
