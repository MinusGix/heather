---
title: Library functions as methods, in the namespace of their type
status: open
labels: [stdlib, names, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

A function about a type should live on the type. Then it is found by typing a dot, and two types can each have a `map`. For
`Option` this works, `o.map(f)`. For lists, the type used most, it doesn't:

```heather
import std::core; import std::num; import std::data;
fn f(xs: List<Nat>) → Nat { xs.map(λ x => x + 1).len() }
```

```
error: unknown field or method `map` on `List`
```

It has to be `len(map(xs, λ x => x + 1))`. The old library had these as methods, about 4,500 functions with a `self`,
and used the dot everywhere. The files that came over from the K1 library have free functions.

About 10,400 of 15,500 functions and theorems in `lib/std` have no namespace. Many belong to a type:
`calculus_recip_error`, `rle_trans`, `analysis_mul_sub`.

## The order

1. `List`: `len`, `map`, `filter`, `append`, `take`, `drop`, `rev`, `nth`, `fold`. Everything else copies
   its style. A function in `namespace List` whose first argument is a list is enough: nothing new is needed in the
   language.
2. `Nat`, `Int`, `Rat`, words and strings: `s.len()`, `n.pow(k)`.
3. Vectors are [[methods-on-the-vector-type]], and maps and sets [[view-class-and-syntax]].
4. Theorems last, a file at a time. The `rename` example of `heather-syntax-v2` moves a name and its uses.
   [[library-browser]] is for marking the ones that look wrong.

## The lists

Uses are calls in `lib/std`, without comments. All the new names are free there.

| Today | Uses | New | Remark |
|---|---|---|---|
| `len(xs)` | 2,651 | `xs.len()` | |
| `append(xs, ys)` | 1,038 | `xs ++ ys` | `List::append` for a proof that names it |
| `nth(xs, i)` | 702 | `xs.get(i)` | An `Option` |
| `map(xs, f)`, `filter(xs, p)` | 508, 194 | `xs.map(f)`, `xs.filter(p)` | |
| `take(xs, n)`, `drop(xs, n)` | 449, 427 | `xs.take(n)`, `xs.drop(n)` | |
| `rev(xs)`, `find(xs, p)` | 113, 99 | `xs.rev()`, `xs.find(p)` | `find` is a local name in places |
| `update(xs, i, f)`, `replace(xs, i, v)` | 159, 115 | `xs.update(i, f)`, `xs.replace(i, v)` | |
| `joined(map(xs, f))` | | `xs.flat_map(f)` | Minus, 2026-12-24, on [cat.hthr](../examples/world/cat.hthr) |
| `joined(xss)`, `concat(xss)` | | `xss.flatten()` | The same function four times: `joined` in `world/text.hthr` and `crypto/sha2_stream.hthr`, `concat` in `tactic/arith/cutsat/diag.hthr`, `Regex::concat` in `text/regex/language.hthr` |
| `foldr(xs, f, z)`, `foldl(xs, f, z)` | 89, 78 | `xs.foldr(f, z)`, `xs.foldl(f, z)` | |
| `or_pad(o, d)` | 50 | `o.unwrap_or(d)` | A copy of `Option::unwrap_or` |
| `range(n)` | 26 | `n.range()` | Minus, 2026-12-24 |
| `at(xs, i, h)`, `list_at(xs, i, h)` | 212, 22 | `xs[i]` | By hand: `h` is found, or stands in a `have` before it |

These are copies, and go when somebody is there: `list_len`, `list_map`, `list_filter`, `list_nth`, `list_foldr`, `list_foldl`, `list_update`, `list_find`, `list_count` and `list_sum_map` (7
uses in all), `engine_append`, `tactic_append`, `cert_append` and `hg_rev` (110, in the tactics), `list_any_bit` and `list_all_bit` (55, `List::any` and `List::all`), and one of `product` and
`list_product`, which both give all pairs.

**How.** Three steps, and the terms stay the same, so `scripts/same-terms` shows whether it went well:

```
RULES="len=List::len nth=List::get map=List::map filter=List::filter take=List::take drop=List::drop rev=List::rev append=List::append"
cargo run --release -p heather-syntax-v2 --example rename -- --root lib $RULES
scripts/dot-calls $RULES -- lib
scripts/capped target/release/heather fmt --write lib
```

`rename` writes `List::len(xs)`, and `scripts/dot-calls` makes `xs.len()` of it. On a copy of `lib/std`, with a replacement in the text in place of `rename`, it changed 6,159 calls and left 154.
Most of those were a local `map`, and the rest was right to stay: `[]`, `Nil`, `_`, and a function that waits for its last argument, `cong_fn(List::drop(xs), h)`. No brackets or words
got lost, and a second run changed nothing. It has **not been checked** with `heather check`.

Two things to know before:

- **`lib/x86` has a `List::map` of its own,** with the arguments the other way round, `List::map(f, xs)`, and also `take`, `drop`, `foldl`, `foldr`, `filter`, `zip` and `range`. 408 of its
  597 files are written by `scripts/rattle-import`. 25 files see both libraries, and 11 of them call one of these functions of `std`, 49 times. There the name is ambiguous, and
  the call needs the long path.
- The names in the Rust code: goals print `len(xs)`, and have to print `xs.len()` from then on.

`camelCase` names (about 450 in `lib/std`) are still to be decided. With step 1, `take(xs, 0) = []` should
hold by computing or be known to `simp`, since every proof about blocks meets it.

Tracked in `docs/library/surface-plan.md`.

## Done when

`f` above checks, and `lib/std/data/list` has its functions on `List`.

## Log

- 2026-12-24: `scripts/prefixes` finds files where most names share a prefix, such as `seg_` in `seg_tree.hthr`: 115 files in `lib/std` with 2,301 names. It suggests the type from the first parameters.
- 2026-12-24: Minus agreed to question 412: lemmas about a function that is no type live in a namespace with its name, `window::len` and `totient::pos`, and the function itself with its type, `xs.window(1, 3)`. In `window.hthr`, nine lemmas are about `take`, `drop` and `-`, and move to the lists.
