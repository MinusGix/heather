---
title: Pass a filename to a native Heather command
reviewed: 2027-01-01
milestone: nc-programs
---
## Done when
You can run a Heather version of wc -c on a named file, pipe the same bytes into it and get the same count. A missing file gives a useful error and a failing exit status.

## Evidence
[cat](../examples/world/cat.hthr) takes a list of names and uses one disk page in turn. [wc](../examples/world/wc.hthr) proves what a generic reader counts across chunk boundaries. [SplitDisk](../lib/std/world/split_disk.hthr) supports independent open files. A native writer with only a disk creates a file, writes its contents and closes it. The [handle proofs](../lib/std/world/split_disk_right.hthr) count the requests on a successful open, distinguish channel slots even when Linux reuses a descriptor and show that a failed copy leaves both handles available to close. The [library checks](../lib/std/world/split_disk_examples.hthr) cover interrupted and short transfers, failed closes and descriptor reuse. The [schedule checks](../lib/native/owning/examples/file_schedule.hthr) exercise both the single Linux transcript and the independent source streams.

The native examples copied 196,821 bytes, reversed 42 open files including binary data and [pasted 65,537 rows](../examples/world/paste_files.hthr). On x86-64 Linux, 21 syscall trace cases showed one close attempt per successful open even after reaching the descriptor limit, a failed read or an output error. Interrupting a write retried the write. Interrupting a close reported the error without a second close. The copy also handled all eight combinations of closed standard descriptors. With a four-descriptor limit, one buffered reader at a time could read four files in succession on descriptor 3.

For each of the three examples, `heather inspect` with `--strict --notes --proof` and `--replay` matched the executable byte for byte with zero kernel axioms. The [history equations](../lib/native/owning/file_history.hthr) identify the requests seen by the disk, the control stream and each closed file. The contracts list the resource primitive signatures assumed by the ownership check. See [the trust base](../docs/trust-base.md) for those assumptions.

## Remaining
The executable entry point still allocates one input page. It can lend that page to standard input or a disk. The two inputs need separate entry points or a way to choose the page owner at startup. The counter in the example uses natural numbers. A machine counter needs an explicit overflow policy.

## Resume
Use a shared `count<R: Read>` with a checked word counter in the two entry points. Compare a pipe with a named file at zero and across page boundaries, then check the missing-file diagnostic and exit status.

## Handoff
Command-line text comes from the initial stack. The disk copies a path and its terminator into its own page. With `SplitDisk`, one buffered reader can keep the input page while another handle writes a file. Close each handle on its parent disk on all exits. See [the copy](../examples/world/file_copy.hthr), [the vector of files](../examples/world/reverse_files.hthr), [the executable tests](../crates/k1-cli/tests/executables_with_resources.rs), [the compiler design](../docs/native/compiler-design.md) and [[owned-io-argv]].
