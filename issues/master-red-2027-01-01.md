---
title: Master red 2027-01-01 (42 k1-cli tests since 1ab363b1e, unread_syntax, library.rs, lints)
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2027-01-01
updated: 2027-01-01
---

Nightly sentinel on master `1ab363b1e600165c73351bb27f336e1a42542938` (Merge branch 'perf/near-gas-and-vm' into master).

`== suite: 1597 passed, 44 failed, 11 ignored ==` and `== lints: FAILED ==`. The full run before it, at `9ced6fcdb429` (2026-12-31), had 1603 passed and 1 failed.
Last full run where everything passed: `89a28c84b946` (2026-12-30, 1545 passed).

These are several causes: 42 tests broke at one merge, one test at another commit, and `library.rs` and the lints were red the night before.

| Failure | Broken by | How that is known |
|---|---|---|
| 42 tests in 15 files of `crates/k1-cli/tests` | `1ab363b1e` Merge branch 'perf/near-gas-and-vm' into master | They pass at its first parent `718dfee3b` |
| `syntax_that_nobody_reads_is_refused` | `718dfee3b` feat(resource): check-time checker, ProgChecked certs, defer hoisting, and RoomVec<LinearT> | Fails there, passes at its first parent `cf116a2bf` |
| `the_rest_of_std_in_the_small_kernel` | Red before: `99090f71e` in the record of 2026-12-31 | Nine of its 13 names were there on 2026-12-31. See below for the other four |
| lints | Red before: `5fcd8dd7a` in the record of 2026-12-31 | The same four warnings |

Yesterday's pull request https://github.com/MinusGix/heather/pull/996 (`master-red-2026-12-31`, not merged) has the details of the last two.

## The search was cut off

`scripts/sentinel run` was stopped at the limit of two hours for a background command, during the search for the commits. The suite had
finished and its counts are published, but the published record has the phase `search` and names no commit for any failure.
The search tests each file separately, on up to four commits here.

- **Finished by the search:** `blocks`, `contracts`, `cross_arch`, `diagnostics`, `elf_corpus`, `executables` and `executables_with_files`.
  Alone, their failing tests fail at `1ab363b1e` and pass at `718dfee3b`, `cf116a2bf` and `9ced6fcdb`.
- **Run by hand afterwards, in the sentinel's checkout:** `executables_with_memory`, `executables_with_resources`, `extern_c`, `front_door`,
  `lexer`, `objects`, `projects` and `race` at `718dfee3b`: `== suite: 80 passed, 0 failed, 0 ignored ==`. Of these, only
  `executables_with_memory` was also run again alone at `1ab363b1e`, where it fails. The others failed there in the full run.
- **Also by hand:** `unread_syntax` fails at `1ab363b1e` and `718dfee3b`, and passes at `cf116a2bf`, `6c2ac2835` and `a40cdbc7b`.

Which commit inside the merged branch is to blame was not looked for.

## 42 tests, since 1ab363b1e

Most print `the kernel can't run the compiler on it (Overflow)`. Others print `the kernel ran out of steps` or `the kernel reached a size
limit`. `run_loads_an_import_once` prints only `8 questions`, so the log doesn't show that it has the same cause.

### blocks

`scripts/test -p heather-k1-cli --test blocks -- --exact a_block_lies_in_the_room_that_c_gives small_items_lie_packed_as_in_c`

```
---- a_block_lies_in_the_room_that_c_gives stdout ----
thread 'a_block_lies_in_the_room_that_c_gives' (16173) panicked at crates/k1-cli/tests/blocks.rs:80:9:
target/debug/heather ["build", "lib/native/owning/examples/squares_in_memory.hthr", "--root", "lib", "--cache", "target/k1-cache", "--obj", "squares.o", "--header", "squares.h", "--export", "square_through_block"]: exit status: 1
lib/native/owning/examples/squares_in_memory.hthr: cannot compile square_through_block: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- small_items_lie_packed_as_in_c stdout ----
thread 'small_items_lie_packed_as_in_c' (16175) panicked at crates/k1-cli/tests/blocks.rs:80:9:
target/debug/heather ["build", "lib/native/owning/examples/bytes_in_memory.hthr", "--root", "lib", "--cache", "target/k1-cache", "--obj", "bytes.o", "--header", "bytes.h", "--export", "through_8", "--export", "through_16", "--export", "through_32"]: exit status: 1
lib/native/owning/examples/bytes_in_memory.hthr: cannot compile through_8: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
```

### contracts

`scripts/test -p heather-k1-cli --test contracts -- --exact with_memory_program_contract_and_note`

```
---- with_memory_program_contract_and_note stdout ----
thread 'with_memory_program_contract_and_note' (4150) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "mem.hthr", "--pie", "--stack", "segment", "--out", "mem", "--contract", "mem.contract", "--note", "--proof", "mem_proof.hthr"]
mem.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
```

### cross_arch

`scripts/test -p heather-k1-cli --test cross_arch -- --exact cross_arch_elf64_objects_execs_and_pies_verified_by_heather_and_readelf`

```
---- cross_arch_elf64_objects_execs_and_pies_verified_by_heather_and_readelf stdout ----
warning: unary Nat reduction in `aarch64_16k_exec_deep_spec`: 16024 kernel ElimNat steps (max literal 1685382400); consider fast arithmetic or avoiding unary recursion on large Nat literals
warning: unary Nat reduction in `aarch64_pie_deep_spec`: 64986 kernel ElimNat steps (max literal 1685382400); consider fast arithmetic or avoiding unary recursion on large Nat literals
thread '<unnamed>' (370) panicked at crates/k1-cli/tests/place/mod.rs:23:9:
["build", "lib/native/elf/parse.hthr", "--export", "Elf::Raw::validate_elf64_deep_u64", "--obj", "elf_val.o", "--header", "elf_val.h"]
lib/native/elf/parse.hthr: cannot compile Elf::Raw::validate_elf64_deep_u64: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
```

### diagnostics

`scripts/test -p heather-k1-cli --test diagnostics -- --exact a_let_is_computed_once`

```
---- a_let_is_computed_once stdout ----
thread 'a_let_is_computed_once' (5359) panicked at crates/k1-cli/tests/diagnostics.rs:532:5:
main.hthr:34:51: error: the kernel ran out of steps before it could decide this declaration. It may still be correct. Prove it in smaller steps, or avoid `Refl()` on a large computation
theorem fibonacci: (power(48))(0, 0) = 7778742049 { Refl() }
                                                  ^^^^^^^^^^
```

### elf_corpus

`scripts/test -p heather-k1-cli --test elf_corpus -- --exact proved_native_elf64_validator_hillclimbs_corpus_and_live_toolchains`

```
---- proved_native_elf64_validator_hillclimbs_corpus_and_live_toolchains stdout ----
thread 'proved_native_elf64_validator_hillclimbs_corpus_and_live_toolchains' (19813) panicked at crates/k1-cli/tests/place/mod.rs:23:9:
["build", "lib/native/elf/parse.hthr", "--export", "Elf::Raw::validate_elf64_u64", "--export", "Elf::Raw::validate_elf64_deep_u64", "--export", "Elf::Raw::count_symbols_u64", "--export", "Elf::Raw::count_relas_u64", "--export", "Elf::Raw::count_dynamic_u64", "--export", "Elf::Raw::count_notes_u64", "--export", "Elf::Raw::count_groups_u64", "--export", "Elf::Raw::wx_clean_u64", "--export", "Elf::Ra …
lib/native/elf/parse.hthr: cannot compile Elf::Raw::validate_elf64_deep_u64: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
```

### executables

`scripts/test -p heather-k1-cli --test executables -- --exact a_program_runs_with_empty_argv_argc_zero a_program_takes_its_arguments_apart a_program_gets_its_arguments segment_stack_runs_under_small_ulimit_s_with_args_and_disk the_output_of_a_program_waits_in_a_page static_pie_executables_cover_all_bss_shapes_and_segment_stack`

```
---- a_program_runs_with_empty_argv_argc_zero stdout ----
thread 'a_program_runs_with_empty_argv_argc_zero' (11541) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "count_args.hthr", "--proof", "count_proof.hthr"]
the kernel doesn't accept the proof about this code, which is a mistake in Heather:
the kernel reached a size limit before it could decide this declaration. It may still be correct. Split it into smaller declarations
---- a_program_takes_its_arguments_apart stdout ----
thread 'a_program_takes_its_arguments_apart' (20257) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "copies.hthr"]
copies.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- a_program_gets_its_arguments stdout ----
thread 'a_program_gets_its_arguments' (596) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "all.hthr"]
all.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- segment_stack_runs_under_small_ulimit_s_with_args_and_disk stdout ----
thread 'segment_stack_runs_under_small_ulimit_s_with_args_and_disk' (24694) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "app.hthr", "--stack", "segment", "--out", "app_seg", "--proof", "proof.hthr"]
app.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- the_output_of_a_program_waits_in_a_page stdout ----
thread 'the_output_of_a_program_waits_in_a_page' (3812) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "marks.hthr", "--proof", "proof.hthr"]
marks.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- static_pie_executables_cover_all_bss_shapes_and_segment_stack stdout ----
thread 'static_pie_executables_cover_all_bss_shapes_and_segment_stack' (29305) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "app.hthr", "--pie", "--out", "app_pie", "--proof", "proof2.hthr"]
app.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
```

### executables_with_files

`scripts/test -p heather-k1-cli --test executables_with_files -- --exact a_program_finds_the_lines_with_a_word a_program_gets_arguments_and_opens_the_files_with_these_names`

```
---- a_program_finds_the_lines_with_a_word stdout ----
thread 'a_program_finds_the_lines_with_a_word' (1665) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "hgrep.hthr", "--proof", "proof.hthr"]
hgrep.hthr: cannot compile main: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- a_program_gets_arguments_and_opens_the_files_with_these_names stdout ----
thread 'a_program_gets_arguments_and_opens_the_files_with_these_names' (1666) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "cat.hthr", "--proof", "proof.hthr"]
cat.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
```

### executables_with_memory

`scripts/test -p heather-k1-cli --test executables_with_memory -- --exact a_program_gets_its_memory_from_linux a_program_with_a_vector_gets_memory_by_itself a_program_with_only_an_output_can_run_out_of_memory a_program_with_a_vector_takes_arguments a_routine_for_bytes_works_on_packed_memory a_vector_that_is_changed_twice_becomes_two segment_stack_works_with_growing_heap static_pie_works_with_growing_heap_and_segment_stack vectors_of_bytes_and_other_small_words_get_memory`

```
---- a_program_gets_its_memory_from_linux stdout ----
thread 'a_program_gets_its_memory_from_linux' (9776) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "keeps.hthr", "--proof", "proof.hthr"]
keeps.hthr: cannot compile main: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- a_program_with_a_vector_gets_memory_by_itself stdout ----
thread 'a_program_with_a_vector_gets_memory_by_itself' (9778) panicked at crates/k1-cli/tests/place/mod.rs:23:9:
["build", "lib/native/examples/last_first.hthr", "--out", "last_first", "--proof", "proof.hthr", "--profile", "build.json"]
lib/native/examples/last_first.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- a_program_with_only_an_output_can_run_out_of_memory stdout ----
thread 'a_program_with_only_an_output_can_run_out_of_memory' (17115) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "squares.hthr", "--proof", "proof.hthr"]
squares.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- a_program_with_a_vector_takes_arguments stdout ----
thread 'a_program_with_a_vector_takes_arguments' (16472) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "bytes.hthr", "--proof", "proof.hthr"]
bytes.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- a_routine_for_bytes_works_on_packed_memory stdout ----
thread 'a_routine_for_bytes_works_on_packed_memory' (19337) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "runs.hthr"]
runs.hthr: cannot compile main: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- a_vector_that_is_changed_twice_becomes_two stdout ----
thread 'a_vector_that_is_changed_twice_becomes_two' (20805) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "again.hthr"]
again.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- segment_stack_works_with_growing_heap stdout ----
thread 'segment_stack_works_with_growing_heap' (22885) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "grow.hthr", "--stack", "segment", "--out", "grow_seg", "--proof", "proof.hthr"]
grow.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- static_pie_works_with_growing_heap_and_segment_stack stdout ----
thread 'static_pie_works_with_growing_heap_and_segment_stack' (23056) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "grow.hthr", "--pie", "--out", "grow_pie", "--proof", "proof_pie.hthr"]
grow.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- vectors_of_bytes_and_other_small_words_get_memory stdout ----
thread 'vectors_of_bytes_and_other_small_words_get_memory' (24744) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "small.hthr", "--proof", "proof.hthr"]
small.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
```

### executables_with_resources

`scripts/test -p heather-k1-cli --test executables_with_resources -- --exact copy_two_simultaneous_open_files_with_defer_and_non_lifo paste_dynamic_open_fd_list_with_defer_and_drain generic_roomvec_open_fd_with_hoisted_defer_and_pcm_ops standalone_resource_contract_note_and_inspect`

```
---- copy_two_simultaneous_open_files_with_defer_and_non_lifo stdout ----
thread 'copy_two_simultaneous_open_files_with_defer_and_non_lifo' (27792) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "copy_two.hthr", "--proof", "proof.hthr"]
copy_two.hthr: cannot compile main: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- paste_dynamic_open_fd_list_with_defer_and_drain stdout ----
thread 'paste_dynamic_open_fd_list_with_defer_and_drain' (27794) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "paste.hthr", "--proof", "proof.hthr"]
paste.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- generic_roomvec_open_fd_with_hoisted_defer_and_pcm_ops stdout ----
thread 'generic_roomvec_open_fd_with_hoisted_defer_and_pcm_ops' (27793) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "cat_rev_roomvec.hthr", "--proof", "proof.hthr", "--contract", "cat_rev_roomvec.contract", "--note"]
cat_rev_roomvec.hthr: cannot compile main: the kernel can't run the compiler on it (Overflow)
---- standalone_resource_contract_note_and_inspect stdout ----
thread 'standalone_resource_contract_note_and_inspect' (2296) panicked at crates/k1-cli/tests/place/mod.rs:38:9:
["build", "copy_two.hthr", "--proof", "proof.hthr", "--contract", "copy_two.contract", "--note"]
copy_two.hthr: cannot compile main: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
```

### extern_c

`scripts/test -p heather-k1-cli --test extern_c -- --exact extern_c_links_and_runs_pure_and_readonly_abi_types`

```
---- extern_c_links_and_runs_pure_and_readonly_abi_types stdout ----
thread 'extern_c_links_and_runs_pure_and_readonly_abi_types' (16324) panicked at crates/k1-cli/tests/extern_c.rs:250:5:
heather build failed:
ext_math.hthr: cannot compile calc: the kernel can't run the compiler on it (Overflow)
```

### front_door

`scripts/test -p heather-k1-cli --test front_door -- --exact documented_commands_work working_examples_check`

```
---- documented_commands_work stdout ----
thread 'documented_commands_work' (19499) panicked at crates/k1-cli/tests/front_door.rs:117:13:
assertion `left == right` failed: book/src/getting-started.md: heather run main::sum 10,20,12
cannot compile sum: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
  left: false
 right: true
---- working_examples_check stdout ----
thread 'working_examples_check' (19562) panicked at crates/k1-cli/tests/front_door.rs:147:9:
examples/compiler-sketch/search.hthr:462:100: error: the kernel ran out of steps before it could decide this declaration. It may still be correct. Prove it in smaller steps, or avoid `Refl()` on a large computation
theorem first_found: cat_alone.table().next_line(story, 30, 0, by decide) = Some(Line::mk(15, 23)) { Refl() }
                                                                                                   ^^^^^^^^^^
examples/compiler-sketch/search.hthr:464:44: error: the kernel ran out of steps before it could decide this declaration. It may still be correct. Prove it in smaller steps, or avoid `Refl()` on a large computation
theorem closed: cat_alone.table().closed() { Refl() }
                                           ^^^^^^^^^^
2 errors in 1 file
```

### lexer

`scripts/test -p heather-k1-cli --test lexer -- --exact it_reads_what_the_rust_lexer_reads hlex_counts_tokens`

```
---- it_reads_what_the_rust_lexer_reads stdout ----
thread 'it_reads_what_the_rust_lexer_reads' (29379) panicked at crates/k1-cli/tests/lexer.rs:51:9:
"target/debug/heather" ["build", "lib/heather/syntax/compiled.hthr", "--export", "lex", "--obj", "lexer.o", "--header", "lexer.h", "--root", "lib", "--cache", "target/k1-cache"]: exit status: 1
lib/heather/syntax/compiled.hthr: cannot compile lex: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- hlex_counts_tokens stdout ----
thread 'hlex_counts_tokens' (29378) panicked at crates/k1-cli/tests/lexer.rs:51:9:
"target/debug/heather" ["build", "examples/world/hlex.hthr", "--out", "hlex", "--root", "lib", "--cache", "target/k1-cache"]: exit status: 1
examples/world/hlex.hthr: cannot compile main: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
```

### objects

`scripts/test -p heather-k1-cli --test objects -- --exact a_function_without_code_is_refused_with_the_reason buffers_and_tables_that_are_chosen_when_the_program_runs lanes_give_what_c_gives_one_by_one the_heap_runs_in_c`

```
---- a_function_without_code_is_refused_with_the_reason stdout ----
thread '<unnamed>' (2102) panicked at crates/k1-cli/tests/objects.rs:1395:13:
fn f(x, y: u64) → u64 { LONG }
f6.hthr: cannot compile f: the kernel can't run the compiler on it (Overflow)
thread 'a_function_without_code_is_refused_with_the_reason' (2091) panicked at crates/k1-cli/tests/objects.rs:1388:5:
a scoped thread panicked
---- buffers_and_tables_that_are_chosen_when_the_program_runs stdout ----
thread 'buffers_and_tables_that_are_chosen_when_the_program_runs' (30942) panicked at crates/k1-cli/tests/objects.rs:1298:9:
["chosen.hthr::at", "2"]: 
cannot compile at: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- lanes_give_what_c_gives_one_by_one stdout ----
thread 'lanes_give_what_c_gives_one_by_one' (30978) panicked at crates/k1-cli/tests/place/mod.rs:23:9:
["build", "lib/native/examples/lanes.hthr", "--obj", "lanes.o", "--header", "lanes.h", "--export", "mixed", "--export", "products", "--export", "parity", "--export", "common_bits", "--export", "over_a_call", "--export", "far_apart", "--export", "signed_total", "--export", "signed_bytes", "--export", "two_gib_along", "--export", "small_letters", "--export", "less_or_seven", "--export", "less_with_s …
lib/native/examples/lanes.hthr: cannot compile signed_total: the kernel can't run the compiler on it (Overflow)
---- the_heap_runs_in_c stdout ----
thread 'the_heap_runs_in_c' (13404) panicked at crates/k1-cli/tests/place/mod.rs:23:9:
["build", "examples/compiler-sketch/heap_for_c.hthr", "--export", "empty_heap", "--export", "take", "--export", "give", "--obj", "heap.o", "--header", "heap.h"]
examples/compiler-sketch/heap_for_c.hthr: cannot compile empty_heap: the kernel can't run the compiler on it (Overflow)
```

### projects

`scripts/test -p heather-k1-cli --test projects -- --exact a_new_project_checks_runs_and_builds commands_know_where_they_are init_keeps_what_is_there run_calls_the_compiled_function run_loads_an_import_once`

```
---- a_new_project_checks_runs_and_builds stdout ----
thread 'a_new_project_checks_runs_and_builds' (15739) panicked at crates/k1-cli/tests/projects.rs:63:9:
["run", "main::sum", "10,20,12"]: cannot compile sum: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- commands_know_where_they_are stdout ----
thread 'commands_know_where_they_are' (15766) panicked at crates/k1-cli/tests/projects.rs:63:9:
["run", "one.hthr::five"]: cannot compile five: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- init_keeps_what_is_there stdout ----
thread 'init_keeps_what_is_there' (16614) panicked at crates/k1-cli/tests/projects.rs:63:9:
["run", "deep::facts::three"]: cannot compile three: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
---- run_calls_the_compiled_function stdout ----
thread 'run_calls_the_compiled_function' (22385) panicked at crates/k1-cli/tests/projects.rs:333:9:
assertion `left == right` failed: ["main::sum", "[]"]
  left: "cannot compile sum: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)\n"
 right: "0\n"
---- run_loads_an_import_once stdout ----
thread 'run_loads_an_import_once' (22476) panicked at crates/k1-cli/tests/projects.rs:401:5:
8 questions
```

### race

`scripts/test -p heather-k1-cli --test race -- --exact programs_in_bench_give_the_answers_of_c`

```
---- programs_in_bench_give_the_answers_of_c stdout ----
thread 'programs_in_bench_give_the_answers_of_c' (28507) panicked at crates/k1-cli/tests/race.rs:8:5:
exit status: 1
find_word doesn't compile, and did in the last run: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
exports = ["find_word::find_word"]
           ^^^^^^^^^^^^^^^^^^^^^^
grep_word doesn't compile, and did in the last run: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
exports = ["grep_word::grep_word"]
           ^^^^^^^^^^^^^^^^^^^^^^
sha256_block doesn't compile, and did in the last run: the kernel can't run the compiler on it (Overflow)
exports = ["sha256_block::sha256_block"]
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^
utf8_valid doesn't compile, and did in the last run: the kernel doesn't accept the proof about this code, which is a mistake in Heather:
the kernel reached a size limit before it could decide this declaration. It may still be correct. Split it into smaller declarations
heapsort doesn't compile, and did in the last run: the kernel can't run the compiler on it (Overflow)
exports = ["heapsort::heapsort"]
           ^^^^^^^^^^^^^^^^^^^^
kruskal doesn't compile, and did in the last run: the kernel can't run the compiler on it (Overflow)
exports = ["kruskal::kruskal_lists"]
           ^^^^^^^^^^^^^^^^^^^^^^^^
radix_sort doesn't compile, and did in the last run: the kernel can't run the compiler on it (Overflow)
exports = ["radix_sort::radix_sort"]
           ^^^^^^^^^^^^^^^^^^^^^^^^
interpreter doesn't compile, and did in the last run: the kernel doesn't accept the proof about this code, which is a mistake in Heather:
the kernel reached a size limit before it could decide this declaration. It may still be correct. Split it into smaller declarations
lz4 doesn't compile, and did in the last run: it calls a function without machine code: the kernel can't run the compiler on it (Overflow)
exports = ["lz4::lz4_into"]
           ^^^^^^^^^^^^^^^
json_scan doesn't compile, and did in the last run: the kernel doesn't accept the proof about this code, which is a mistake in Heather:
the kernel reached a size limit before it could decide this declaration. It may still be correct. Split it into smaller declarations
```

## syntax_that_nobody_reads_is_refused, since 718dfee3b

`scripts/test -p heather-k1-cli --test unread_syntax syntax_that_nobody_reads_is_refused`

The refusal now lists `resource_primitive` too, and the test expects the list without it.

```
---- syntax_that_nobody_reads_is_refused stdout ----
thread 'syntax_that_nobody_reads_is_refused' (28947) panicked at crates/k1-cli/tests/programs/mod.rs:53:5:
1 of 24:
theorem f: 3 = 3 { Refl() } register simp f;
expected ``register simp` is not supported: nothing reads it. There are `rw`, `positivity`, `omega`, `grind`, `native` and `tactic`
` in
/tmp/heather-programs-28944-unread-syntax/f6.hthr:2:38: error: `register simp` is not supported: nothing reads it. There are `rw`, `positivity`, `omega`, `grind`, `native`, `resource_primitive` and `tactic`
theorem f: 3 = 3 { Refl() } register simp f;
                                     ^^^^
```

## the_rest_of_std_in_the_small_kernel, red before

`scripts/test -p heather-k1-cli --test library the_rest_of_std_in_the_small_kernel`

New since 2026-12-31 are the three names in `open_fd` and the one in `open_fd_list`. `git log -S` finds these names
first in `cf116a2bf` (feat(resource): wire Native::Resource::Bridge into heather build and dogfood Linux CLIs), and `718dfee3b` changed
`paste_round` again. The test was not run on those commits.

```
---- the_rest_of_std_in_the_small_kernel stdout ----
std: 16878 declarations, 456 unfinished of 459 on the list, 13 new, 0 that don't exist any more
thread '<unnamed>' (554) panicked at crates/k1-cli/tests/library.rs:106:9:
std: the small kernel doesn't finish these in 5000000 steps:
  std::world::multi_disk::MultiDisk::ask_preserves_tickets
  std::world::multi_disk::MultiDisk::less
  std::world::multi_disk::SplitDisk::Example::demo_spec
  std::world::multi_disk::SplitDisk::Example::open_step_ok
  std::world::multi_disk::SplitDisk::ask_preserves_tickets
  std::world::multi_disk::SplitDisk::copy_preserves_ticket
  std::world::multi_disk::SplitDisk::copy_two_open_files_conserves
  std::world::multi_disk::SplitDisk::less
  std::world::multi_disk::SplitFile::less
  std::world::open_fd::StandardDisk::ask_read_byte_at_less
  std::world::open_fd::StandardDisk::ask_read_chunk_less
  std::world::open_fd::StandardDisk::read_raw_line_len::loop_eq
  std::world::open_fd_list::OpenFdList::paste_round::loop_eq
Did your change make them more expensive? If it has to be so, or they are new, run `UNFINISHED=write scripts/test -p heather-k1-cli --test library std`. The commit says why.
```

## lints, red before

`scripts/test --lints` (clippy of Rust 1.100.1). Only the headings of the warnings:

```
warning: this `if` can be collapsed into the outer `match`
  --> crates/k1-arena/src/calls.rs:70:21
error: `heather-k1-arena` (lib) generated 1 warning (run `cargo clippy --fix --lib -p heather-k1-arena -- --no-deps` to apply 1 suggestion)
error: `heather-k1-arena` (lib test) generated 1 warning (1 duplicate)
warning: manual implementation of `.is_multiple_of()`
   --> crates/k1-cli/src/inspect/elf.rs:512:54
warning: manual implementation of `.is_multiple_of()`
   --> crates/k1-cli/src/inspect/elf.rs:525:39
warning: manual implementation of `.is_multiple_of()`
   --> crates/k1-cli/src/inspect/elf.rs:551:16
error: `heather-k1-cli` (lib) generated 3 warnings (run `cargo clippy --fix --lib -p heather-k1-cli -- --no-deps` to apply 3 suggestions)
error: `heather-k1-cli` (lib test) generated 3 warnings (3 duplicates)
error: warnings are denied by `build.warnings` configuration
```

## GitHub

GitHub's run on the same commit failed too, in `programs`, `race`, `small-kernel`, `cli` and `result`:
https://github.com/MinusGix/heather/actions/runs/53068742953

## Done when

A full run of the suite on master passes, lints included.
