# What the small kernel doesn't finish

`library.rs` checks `lib/std` with the small kernel too, and gives each proof a number of steps. The proofs that need more are listed here by name, one on each line. They rest on the fast kernel alone ([trust-base.md](../../../../docs/trust-base.md)).

**If the test names a proof that isn't on the list,** look first whether your change made it more expensive. If it is new, or it has to be so, write the list again and say in the commit why:

```sh
UNFINISHED=write scripts/test -p heather-k1-cli --test library std
```

For `std` this takes about four minutes on four cores. `cost` in place of `std` is the other list.

**After a merge there is nothing to do.** Git keeps the lines of both sides (`merge=union` in `.gitattributes`). A line too many, a line twice or a wrong order does no harm, and the next `UNFINISHED=write` tidies up. The test says when many of the proofs finish now, or when names don't exist any more.

**A line with `#` is the reason** for all names that begin like it, up to the next longer one. A name without a reason fails the test. Reasons are written by hand, and `UNFINISHED=write` keeps them.

**The list has more names than the test needs.** It has what takes over 4 million steps (`cost`: 16), and the test allows 5 million (`cost`: 20). So a proof doesn't come and go with small changes: one that isn't listed has to take a quarter more steps before the test names it.

`$instance` stands for all instances of a module that have no name of their own, and `$test` for all of its tests.

How many there are in an area: `grep -c ^std::memory::heap std.txt`.
