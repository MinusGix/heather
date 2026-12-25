---
title: Several first builds at once each check the whole compiler, and can use up the memory
status: open
labels: [k1,native,cli,testing]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-25
---

`heather build` checks the compiler in `lib/native` before its first use, and keeps the result in the cache. If several builds start with an empty
cache, each does all of it. *Example:* `scripts/test -p heather-k1-cli --test objects` in a new checkout starts nine builds with the debug binary. Each used up to
1.8 GB, and on a machine with 16 GB the kernel stopped two of them. The tests `a_c_program_links_and_calls_proved_code` and
`a_function_without_code_is_refused_with_the_reason` failed for that, without a reason in the output. With a full cache all pass.

A third one, `a_main_becomes_a_program_without_a_linker`, compares the end of the output. If its build is the first, the line "Checking the compiler, …" stands there.

A full `scripts/test` hasn't shown this, since it checks `lib/` before the tests.

## Done when

A second build waits for the first one that checks the compiler, and then takes its result. And the third test doesn't care who was first.

## Log

- 2026-12-24: `documented_commands_work` in `front_door.rs` has the same: `heather run examples/first-steps/hello.hthr` printed "Hello!" and then the line "Checking the compiler, …", and the test compares word for word. It fails each time the cache is empty for this checker, and passes when one runs it again. So `scripts/test -p heather-k1-cli --test front_door` fails once after each change to the checker. `stable` in that file could leave the line out.
- 2026-12-25: In a full run on e9a88cc06 `blocks.rs` took 1,427 s, and right after it 32 s by itself. My guess, not looked into: it met modules that were not in the cache yet, and checked them with the debug binary.
