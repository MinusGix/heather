---
title: owned fn: an if writing a buffer on a word an earlier if assigned reflects as the earlier if
status: open
labels: [ownership,reflector]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

An `if` that assigns a word, followed by an `if` on that word that
writes a buffer, reflects wrongly: the second `if`'s write is lost and
its test is the first's. The checker then refuses the program ("code
mismatch in reflected body: a value has the wrong shape (a reflection
bug)"):

    owned fn za(buf: &mut List<u8>, total: u64) → u64 {
        let mut show: u64 = 0;
        if 0 < total { show := 1; }
        if show = 1 { buf[0] := 1; }
        show
    }

Reflected (the program as `publish` saw it):

    Do(Lit(64, 0), Join(TLt(Loc(0), Arg(1)), …Yield([1]), …Yield([0]),
      Do(Lit(64, 0), Join(TLt(Loc(0), Arg(1)), …Yield([1]), …Yield([0]),
        Ret([Loc(4), Loc(0)])))))

No `TEq`, no `Write`, and `Ret` answers a word for the written buffer. A
word-only second `if` (`if show = 1 { r := 7; }`) is right, and so is
writing unconditionally and adding the flag (`buf[out] := d; out := out +
show;`, how examples/owned-native/filters.hthr's `wc_c` spells its
digits). Raising the memo keys' render fuel does not change it, so the
`if:` memo is not colliding by truncation; the second `if`'s scrutinee,
with `show`'s `if` substituted into it, is likely read as the first.
