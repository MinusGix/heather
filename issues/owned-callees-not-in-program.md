---
title: owned fn: a &mut helper called once is reflected (and run) once per use of its result
status: closed
labels: [ownership,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

Since master's multi-function closures (a called `owned fn`'s program is
spliced into its caller's, `callee_of` / `splice` in owned.hthr), helpers
place. But a helper that writes a `&mut` buffer and whose result buffer is
used more than once is **called once per use**: the reflector sees `let`s
substituted ([[owned-reflector-let-sharing]]), and only a tuple-returning
call is shared (`reflect_call_shared`). In a buffered `untab`

    owned fn spaces7(buf: &mut List<u8>, n: u64) { for i in 0..n { … buf[i] := … } }
    … while … {
        let k: u64 = io::read(&mut w, 0, &mut buf, n);
        … spaces7(&mut buf, k);
        let put = io::write(&mut w, 1, buf, k);   // one use of the result
        …                                           // the loop's next state: another
    }

the lifted loop's body has `call routine 2 (10, 11, 34)` twice on one path
(before the write, and again for the next state), on the same buffer. The
second call runs on the buffer the first already changed: harmless for an
idempotent helper (tabs to spaces), wrong for any other (an increment). So
the IR is not a faithful reflection of the source there, and what
`check_sound` / `placement_sound` prove is about the IR.

Wanted: a call with `&mut` arguments reflected once and shared by key (as
`reflect_call_shared` does for tuples, and `reflect_io_call` for I/O
calls), and a test with a non-idempotent helper whose result buffer is
used twice. (The same `untab` then also hits the planner: no registers for
the loop's routine, eight state words with the world.)

## Log

- 2026-12-03: -
