# `Index(xs)`: a place in a list, a matrix or a map, as a value

Status: a trial, 2026-12-25. Everything here checks today, in [examples/index-sketch](../../examples/index-sketch/index.hthr), and nothing of it is in the library yet. [What Minus has to decide](#8-what-to-decide) is at the end.

## In short

- `Index(xs)` is a number together with the proof that it is inside `xs`. `find` can answer `Option<Index(xs)>`, and `xs[i]` needs no test and no further proof.
- **When `xs` changes, `i.follow()` is the same place in the new list.** Each operation says once what it does to places. Heather puts that together for all operations between the two lists, and one never writes it down.
- **"Still inside" isn't enough.** After an insertion in front, `i` is still inside and stands for another item. Today `ys[i]` accepts that. One line in the elaborator lets the library refuse it, and with that all programs here check unchanged.
- One type for lists, arrays, matrices and maps works. For a map I would say `Key(m)`, which is another name for the same type.

## 1. The type

```heather
struct Index<A>(xs: List<A>) {
    at: ℕ,
    inside: ∥at < len(xs)∥
}

struct Gap<A>(xs: List<A>) {
    at: ℕ,
    inside: ∥at <= len(xs)∥
}
```

`Gap(xs)` is a place *between* two items, or at an end. There is one more of them than there are items. `insert` takes a gap, and `set` and `remove` take an index, so the two can't be mixed up.

The bars `∥…∥` say that it doesn't matter which proof it is. So two indices with the same number are equal, and when the program runs, an index is just the number.

## 2. Three programs

**Find an item, and change it** ([find.hthr](../../examples/index-sketch/find.hthr)):

```heather
fn grow_and_replace<A: Compare>(xs: List<A>, x, y, new: A) → List<A> {
    match xs.find(x) {
        Some(i) => {
            let mut now := xs.push(new);
            now := now.insert(now.first_gap(), new);
            now.set(i.follow(), y)
        },
        None => xs
    }
}
```

**Binary search that gives a gap, and an insertion there** ([insert.hthr](../../examples/index-sketch/insert.hthr)):

```heather
fn gap_for<A: Compare>(xs: List<A>, key: A) → Gap(xs) {
    let mut lo := xs.first_gap();
    let mut hi := xs.last_gap();
    while lo.at < hi.at {
        let m := lo.middle(hi);
        if xs[m] < key {
            lo := m.after();
        } else {
            hi := m.before();
        }
    }
    lo
}
```

This is where the type helps most. The [same search with numbers](../../examples/loops-sketch/plain_search.hthr) tests `hi <= len(xs)` in each round, only because a loop can't say what it keeps. Here the types of `lo` and `hi` say it. "Sorted" gets shorter too, `∀ i, j: Index(xs), i.at <= j.at → xs[i] <= xs[j]`,
and so does the theorem that the list is still sorted after the insertion: no bound stands in either.

**A graph whose edges are places in its own nodes** ([graph.hthr](../../examples/index-sketch/graph.hthr)). An edge can't have the type `Index(nodes)`, because the edges are in `nodes`: the type of the list would depend on the list. Two ways lead out of that:

| | An edge is | A new node | Reading an edge |
| --- | --- | --- | --- |
| **A number, and the graph has a proof** | `ℕ`, with `links: ∀ node ∈ nodes, ∀ k ∈ node.next, k < len(nodes)` beside it | the other nodes stay as they are, and `links` is proved again | `g.next(i)` gives a `List<Index(g.nodes)>` |
| **A place below a count** | `Below(n)`, and the graph has `n` nodes | each edge gets the type `Below(n + 1)`, so the program goes through all of them | gives a place by itself |

I recommend the first. It is also how the ring in [the ownership design](../language/ownership-k1-design.md#4-things-that-arent-trees) is written. Users of the graph see only places: `add` and `link` take them, and `next` gives them. So `walk` goes along edges without any test.

## 3. What happens to a place when the list changes

An operation says once what it does. This is `insert`:

```heather
inst fn insert_step({ xs: List<A> }, { g: Gap(xs) }, { x: A }) → Step(xs, xs.insert(g, x)) {
    Step {
        kept: λ i => Unit,
        to: λ i => if i < g.at { i } else { i + 1 },
        item: λ i y => y,
        same: λ i y k h => (nth_insert(xs, g, x, i)).trans(h)
    }
}
```

- `kept`: which places are still there. Here all are (`Unit` is always true). For `remove(k)` it is all but `k`.
- `to`: where a place goes.
- `item`: what is there now, if it was `y` before. For `set(k, x)` it is `x` at `k`, and `y` elsewhere.
- `same`: the proof of this.

| Operation | `kept` | `to` | `item` |
| --- | --- | --- | --- |
| `push(x)` | all | stays | the same |
| `insert(g, x)` | all | one further from `g` on | the same |
| `set(k, x)` | all | stays | `x` at `k` |
| `remove(k)` | all but `k` | one back after `k` | the same |

**`i.follow()`** goes from any list to any later one. Heather finds the operations in between by looking at how the new list was made, and joins their steps. The theorem `i.followed(ys := …)` says what is there now: the same item, or what a `set` has put there.

If a place may be gone, `follow` needs a proof, and `by ground` finds it from a test in scope:

```heather
let xs := from.remove(k);
if i.at = k.at { 0 } else {
    let j: Index(xs) := i.follow();
    xs[j]
}
```

Without the test it is refused, with the case that is missing:

```
error: `i.follow` needs `Follows::then<Nat, from, from, List::remove(from, k)>.way.kept(i.at)`. Nothing in scope proves it, nor does `by ground`:
ground: can't prove `Empty`
  k.at := i.at
```

The end is good, and the first line isn't. It should say `¬(i.at = k.at)`.

**Is this too opaque?** That was the worry. I see it this way:

- One *writes* `follow` where a place moves on. So one sees in the program that something happens there. A place never changes silently.
- What an operation does stands in one place, next to the operation, and reads like the table above.
- An operation that says nothing about places is refused: "there is no instance of `Follows<Nat>(from, rev(from))`".

**What it can't do:** it sees only operations that stand in the type of the new list. If the list comes out of a loop or of another function `f(xs)`, `f` has to say its own step. That is right, since nobody else knows it, but it is work for each function.

## 4. The trap: still inside, and another item

```heather
fn still_inside(xs: List<ℕ>, i: Index(xs)) → ℕ {
    let now := xs.insert(xs.first_gap(), 0);
    now[i]
}
```

`i` belongs to `xs`, not to `now`. This checks today, and reads the item *before* the one that `i` was for. The reason: `ys[i]` asks only whether the number is inside.

The right rule is that `ys[i]` with `i: Index(xs)` needs `ys = xs`. One can write that rule in the library. But then every `xs[i]` is refused, because the elaborator proves what stands in brackets only with a hypothesis or with `omega`, and `omega` knows nothing about `xs = xs`. I tried one more line there, in a scratch build: the three
programs check unchanged, and `still_inside` is refused. It isn't in the branch, since nothing was to go into the elaborator yet. [The issue](../../issues/an-index-reads-only-its-own-list.md) has it.

So there would be two kinds of access, and one sees which is meant: `xs[3]` with a number needs `3 < len(xs)`, and `xs[i]` with an index needs the right list.

## 5. One type for all that has places

[every_container.hthr](../../examples/index-sketch/every_container.hthr) has it for lists, arrays, matrices and maps:

```heather
class Indexed<C: Sort>: Sort(1) {
    Name: Sort,                                             // a number, a row and a column, a key
    Item: Sort,
    within: C → Name → Sort,
    get: (xs: C) → (i: Name) → ∥within(xs, i)∥ → Item,
}

struct Index<C: Indexed>(xs: C) {
    at: C.Name,
    inside: ∥C.within(xs, at)∥
}
```

**Why not on `Operator::Index`,** the class behind `xs[i]`? It answers another question: *may one write `xs[i]` with an `i` of this type?* A list has many such types, `ℕ`, `u32`, `u64` and now `Index(xs)` itself. So "the" type of places of a list can't be read off it. `Indexed` says that each container has one name for its places.

`follow` works for this type too. It is tried for `++` on lists and for `insert` on maps. In a map a place never moves: `insert` keeps every key, and removing `k` would keep all but `k`.

**What one gives up with the general type:** `omega` doesn't know that `C.within(xs, i)` is `i < len(xs)` for a list, so a proof has to say it once (`have here: i < len(xs) := there;`). If this goes into the library, that should be repaired first ([issue](../../issues/small-gaps-met-in-the-index-sketch.md)). The three programs use the type for lists alone.

**The name for maps.** `Index(m)` is odd for a map, because nothing is counted. `k: Key(m)` says what it is: a key that is in `m`. I would make it a second name and not a second type:

```heather
fn Key<K: Route, V>(m: TrieMap<K, V>) → Sort { Index(m) }
```

A matrix has two numbers in one index, and `Index(A)` is what mathematics calls it. `Gap` exists only for what has an order: lists, and not maps or matrices. The name clashes with a `Gap` in the real numbers (`std::num::creal_lipschitz`), which should be called `CReal::Gap` anyway.

## 6. References

A reference is a place together with the right to look there. So the two belong together, but they aren't the same thing:

| | `i: Index(xs)` | `r: &{xs} A` |
| --- | --- | --- |
| What it is | a value. One can copy and store it | a right that ends |
| While it lives, `xs` | may change, also by a `push` that moves everything in memory | may not change, or not move |
| After a change | `i.follow()` | gone |
| When the program runs | a number, and an addition at each access | an address |
| It can be stored inside `xs` | as a number with a proof, as in the graph | no |

From one to the other: `&xs[i]` makes a reference of a place, and gives up nothing, since the place is still there. A reference could give its place back (`r.place()`), if the type of `r` keeps the number.

So my answer to "a relation to `&{xs} blah`" is: **a place is what is left of a reference when the borrow ends.** Where Rust makes one choose between a reference that blocks `xs` and a number that can be wrong, `Index(xs)` is a number that can't be wrong.

`Spot(t)` of the ownership design is something third. It says that a place is still *free*, and it can be used once. It isn't an `Index`, since nothing is there yet. It is closer to a `Gap` together with the right to fill it.

## 7. What the language lacks

- [`ys[i]` with a place of `xs`](../../issues/an-index-reads-only-its-own-list.md), see section 4. The most important one.
- [`i.followed()` finds the wrong list](../../issues/instance-chosen-before-its-type.md) unless one writes `ys := …`. A person would think that the goal says it.
- [Small gaps](../../issues/small-gaps-met-in-the-index-sketch.md): the length of `[x, ..drop(xs, n)]`, proofs in bars that one has to name first, what `omega` sees of a class, and the message above.

Repaired on the way: `omega` took `(e: T)` and `e` for two numbers ([issue](../../issues/omega-and-a-word-with-its-type.md)), and `ground` could leave a value out of a proof, which the kernel then refused.

## 8. What to decide

1. **Does it go into the library, for lists first?** I recommend it: `Index(xs)`, `Gap(xs)`, `Step` for the operations of `List`, and `find` and `lower_bound` that give places. The general type comes after that, once `omega` sees through the class.
2. **May `ys[i]` be refused if `i` belongs to another list?** I recommend it, with the line of section 4. Without that, the type promises more than it keeps.
3. **`Key(m)` for maps, as a second name?** I recommend it.
