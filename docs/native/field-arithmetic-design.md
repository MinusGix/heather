# Arithmetic mod a large prime

Status 2026-12-24: a proposal. The multiplication in it is proved, in
[limbs.hthr](../../lib/std/number/limbs.hthr), for numbers held as lists of `ℕ`. Nothing is compiled yet.
The issue is [field-arithmetic-language](../../issues/field-arithmetic-language.md).

## In short

- X25519 computes mod `2^255 - 19` and Poly1305 mod `2^130 - 5`. Such a number needs several words, its **limbs**.
- **One function** multiplies for every such prime, and **one theorem** says what the result stands for.
- Limbs may grow past their size, so additions need no carries. **How far they may grow is evaluated**, by running
  the same function on the largest limbs. Nobody writes a proof about bounds.
- What is left for the compiler is a list of word operations without a branch. That takes a small language of
  its own, which ends in the one path of [the compiler](compiler-design.md#15-small-languages-on-top).

## The numbers

Five limbs of 51 bits hold a number mod `2^255 - 19`. `[x0, x1, x2, x3, x4]` stands for

```
x0 + x1 * 2^51 + x2 * 2^102 + x3 * 2^153 + x4 * 2^204
```

A product has a part from `2^255` on. Mod this prime `2^255 = 19`, so that part comes back at the bottom, times 19.
This is all that the multiplication uses, and it is the only condition of its theorem:

```heather
theorem mul_limbs_value({ n: ℕ }, { b: Mod(n) }, { c: ℕ }, xs, ys: List<ℕ>, h: b ^ len(ys) = Mod::of_nat(c)):
    limbs(b, mul_limbs(c, xs, ys)) = limbs(b, xs) * limbs(b, ys)
```

`b` is the base, `2^51` here. For `h` the kernel evaluates `(2^51)^5` mod `n` and finds 19. `n` doesn't have to be a prime.

| Modulus | Base | Limbs | `c` | Words for the sums |
| --- | --- | --- | --- | --- |
| `2^255 - 19` | `2^51` | 5 | 19 | 128 bits |
| `2^130 - 5` | `2^26` | 5 | 5 | 64 bits |

Each is an instance of a few lines.

## Bounds

A limb has 51 bits of the number, and a word has 64. The room between them is why a sum is just five additions.
Before a product we must know that its sums fit, and after it the limbs have to become small again.

**Every step grows with its arguments.** Larger limbs give larger sums, and larger sums give larger carries. So the
largest result comes from the largest arguments, and evaluating the function there gives the bound:

```heather
theorem mul_limbs_le(c: ℕ, …, h: LimbsLe(xs, zs), g: LimbsLe(ys, ws)): LimbsLe(mul_limbs(c, xs, ys), mul_limbs(c, zs, ws))

theorem mul_25519_fits(…, h: LimbsLe(xs, top_25519), g: LimbsLe(ys, top_25519)):
    LimbsLe(mul_limbs(19, xs, ys), map(top_25519, λ _ => 2 ^ 128 - 1)) {
    (mul_limbs_le(19, h, g)).within(_, Refl())
}
```

`%` is the exception: `x % 2^51` doesn't grow with `x`, but it is below `2^51`.

For `2^255 - 19`, starting from limbs up to `2^52`:

| After | Largest limb |
| --- | --- |
| the product | below `2^111` |
| one pass of carries | below `2^60` in the first limb, `2^51` in the others |
| a second pass | `2^51 + 18` in the first limb, `2^51` in the others |

Sums fit 128 bits for limbs up to `2^60`. So several hundred numbers can be added before a product, and the carries wait.

**Subtraction needs one more idea.** `x - y` gets smaller when `y` grows, and it may not go below zero. The usual way is
`x + 2n - y`, with `2n` written in limbs that are each at least as large as those of `y`. Its bound is that of `x + 2n`,
and the condition `y <= 2n`, limb by limb, is evaluated like the others. This isn't written yet.

## From numbers to words

The functions are on lists of `ℕ`, which is good for proofs and useless for a processor. For five limbs the lists
disappear: `mul_limbs(19, [x0, …, x4], [y0, …, y4])` evaluates to five sums of products. On words the same sums have the same
value as long as **each step** fits. `mul_25519_fits` says so for the final sums only. It is enough for the parts of a sum, since
nothing is subtracted, but a carry added to the next limb is a step of its own and isn't covered.

I propose a language of expressions for this, small enough to print here:

```heather
inductive Code { Input(i: ℕ), Const(k: ℕ), Add(x, y: Code), Mul(x, y: Code), Low(x: Code, bits: ℕ), High(x: Code, bits: ℕ) }
```

with three meanings, each a short function:

- `value`, in `ℕ`. The theorems above are about it.
- `bound`, for given bounds of the inputs: the largest value of each part. One theorem says `value <= bound`.
- `words`, what the machine does. One theorem says that it equals `value` if every `bound` fits its word.

The program for a prime is then *computed* from the prime, the base and the number of limbs. `mul_limbs` on expressions instead
of numbers gives it. The check that everything fits is one evaluation, and it covers each step.

**Placing the carries** can be left to a function that nobody has to trust: it proposes places, and `bound` accepts them or not. That is
the "tested suggestion" of [the compiler's design](compiler-design.md#3-the-ideas-that-carry-it).

**Constant time** comes for free up to here, because `Code` has no branches and no addresses. Two steps still need care:
the last subtraction that makes a number unique, and the choice between two points in X25519. Both are usually done with a mask.

## Order of work

1. `sub`, `square`, a product with a small constant, bytes in and out, and the unique form below `n`.
2. `Code` with its three meanings, and `mul_25519` as its first program.
3. In the compiler: a product of two 64-bit words with all 128 bits, and an addition with carry
   ([x86-wide-multiply-and-carry](../../issues/x86-wide-multiply-and-carry.md)). `2^130 - 5` with 26-bit limbs doesn't need them, so it can come first.
4. Poly1305, with the test vectors of RFC 8439. Then the ladder of X25519, with those of RFC 7748.

[Fiat Cryptography](https://github.com/mit-plv/fiat-crypto) has gone this way in Coq, and the idea of computing bounds and programs
from the prime comes from there. Its bounds analysis goes over ranges with a lower and an upper end. Here the upper end is enough,
because every step grows with its arguments.

## Questions

**184. One size for all limbs, or two?** On 32-bit words, `2^255 - 19` is usually ten limbs of 26 and 25 bits in turn, because 25.5
bits isn't possible. Then some products count twice, and `limbs` needs a list of sizes in place of one base. *I recommend one size.* It covers every
64-bit program, and `2^130 - 5` everywhere. The second kind matters for vectors, where it can be added as another `value`.

**185. How should a program hold such a number?** A list with a proof of its length, as now, or a record `Fe { x0, x1, x2, x3, x4: u64 }`:

```heather
fn mul(x, y: Fe) → Fe
theorem mul_right(x, y: Fe, …): (mul(x, y)).value = x.value * y.value
```

*I recommend the record for programs, and the list inside the proofs.* The compiler knows records of words, and nobody has to say `len(xs) = 5`.

**186. What does one write to get it?** The issue suggests a new declaration, `field def Fe25519 = 2^255 - 19 limbs 5 x 51;`.
*I recommend no new syntax:* a value, and a function that makes the program from it.

```heather
fn curve → Layout { Layout { modulus: 2 ^ 255 - 19, bits: 51, count: 5, wrap: 19 } }
fn mul_code → Program { curve.multiply }
```

`curve.fits = true` is evaluated, and one theorem covers every layout for which it holds.
