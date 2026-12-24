---
title: Every jump of the compiler has five or six bytes, where two would mostly do
status: open
labels: [k1,native,machine-code]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. A jump to a place at most 127 bytes away fits in two bytes. The compiler always writes the long form, since the size of a piece must not depend on where it stands.

**What it would give.** The code of 25 programs of [bench](../bench/README.md), put together again by `as` with the short forms, has 9,321 bytes in place of 10,598, which is 12% less. It isn't faster: the mean of 25 programs is 1.00, 0.99 and 0.99 of the time at the three sizes. Single programs move by 20% in both directions, which is [where their loops start](native-loop-placement.md). So this is for the size of a program, and can wait.

**How.** One pass is enough. Lay the code out with long jumps, and mark each jump that would fit. If some get shorter, no distance grows, so all marked ones still fit. Then

- a row of `machine/place` says of its jumps whether they are short, and `fork_size` and `last_size` use that;
- `order_right` holds for any rows, so it needs the short lines and nothing else;
- `Native::Bytes` has to prove that a marked distance fits in a byte. Either from the layout, as above, or by a test of all marks at once, with the long jumps if it fails. Neither can refuse a program.

**Done when** jumps that fit are short, and no program is refused for it.
