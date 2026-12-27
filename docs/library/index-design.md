# `Index(xs)`: a place in a list, a matrix or a map, as a value

Status: built for lists on 2026-12-25 ([index.hthr](../../lib/std/data/list/index.hthr)) and for maps as `Key(m)` on 2026-12-27 ([key.hthr](../../lib/std/data/map/key.hthr)). [SortedVec](../../lib/std/data/vec/sorted_vec.hthr) uses `Index(xs)`/`Gap(xs)`; `FinMap`, `TrieMap`, `SummaryMap`/`TreeMap`, `SortedMap`, `Memory::Table`, `HashMap`, `SlotMap`, and `DataNatMap` implement `Keyed` and `Key(m)`.

## In short

- `Index(xs)` is a number together with the proof that it is inside `xs`. A search can answer `Option<Index(xs)>`, and `xs[i]` needs no test and no further proof.
- **`ys[i]` is refused for any other list,** also if the number is inside. After an insertion in front it would be another item.
- **When `xs` changes, `i.follow()` is the same place in the new list.** Each operation says once what it does to places. Heather puts that together for all operations between the two lists, and one never writes it down.
- `Index(xs)` counts in ℕ, and `Index(xs, u64)` in a word. Machine code can hold the second one, and reads `xs[i]` without a test.
- **Use it for what a function takes and gives back, and not inside of loops.** [What it saved](#what-it-saves) in a real file: 8% of the words, and hardly a line.

## 1. The type

```heather
struct Index<A>(xs: List<A>, N: Type := ℕ, inst number: Natural<N>) {
    at: N,
    inside: ∥at.toNat() < xs.len()∥,
}
```

`Gap(xs)` is the same with `<=`: a place *between* two items, or at an end. There is one more of them than there are items. `insert_at` takes a gap and `remove_at` an index, so the two can't be mixed up.

`Index::of(xs, 3)` makes one, and `omega` finds the proof.

The bars `∥…∥` say that it doesn't matter which proof it is. So two indices with the same number are equal, and when the program runs, an index is just the number.

## 2. Three programs

**Find an item, and change it** ([find.hthr](../../examples/index-sketch/find.hthr)):

```heather
fn grow_and_replace<A: Compare>(xs: List<A>, x, y, new: A) → List<A> {
    match xs.index_of(x) {
        Some(i) => {
            let mut now := xs ++ [new];
            now := now.insert_at(Gap::of(now, 0), new);
            now[i.follow()] := y;
            now
        },
        None => xs,
    }
}
```

**Binary search that gives a gap, and an insertion there** ([sorted_vec.hthr](../../lib/std/data/vec/sorted_vec.hthr)). The search says where the item is, or where it would go:

```heather
inductive SortedVec::Place<A: Compare>(xs: List<A>, x: A) {
    Here(i: Index(xs), is: xs[i] = x),
    Missing(g: Gap(xs), before: ∀ a ∈ xs.take(g.at), a < x, behind: ∀ a ∈ xs.drop(g.at), x < a),
}

fn remove(s: SortedVec<A>, x: A) → SortedVec<A> {
    match s.search(x) {
        Here(i, _) => SortedVec { items: s.items.remove_at(i), increasing: Squash::mk(s.in_order.remove_at(i)) },
        Missing(_, _, _) => s,
    }
}
```

### What it saves

I wrote the first version of `SortedVec` twice, once with places and once with numbers and their proofs, and otherwise the same:

| | With places | With numbers |
| --- | --- | --- |
| Lines | 213 | 217 |
| Words | 1,097 | 1,192 |
| "This is in order" | `{ i, j: Index(xs) }, le: i.at <= j.at` | `{ i, j: ℕ }, p: i < xs.len(), q: j < xs.len(), le: i <= j` |
| `remove_at(xs, i)` past the end | can't be written | gives `xs` as it is |

So the statements get shorter, and **the functions don't**. The file that both replace had 706 lines, but that comes from today's language and not from places.

**In a loop, numbers are simpler.** My first sketch had `lo` and `hi` as gaps, because a loop couldn't say that they stay inside. Now [Heather finds that by itself](../../issues/what-a-loop-keeps-is-found.md). So the search counts with numbers. In `SortedVec` it is a function of its own, `bisect(n, p)`, and the answer becomes a `Gap` once it is there: `Gap::of(s.items, bisect(…))`. The [small kernel](../../issues/small-kernel-repeats-shared-terms.md) checks that much faster, too.

**Where it doesn't fit:** [lib/native/text.hthr](../../lib/native/text.hthr) goes through a text by what is left of it, and the heap is a tree. Neither has a position in it. Compiled code has many, and most are the variables of loops.

**A graph whose edges are places in its own nodes** ([graph.hthr](../../examples/index-sketch/graph.hthr)). An edge can't have the type `Index(nodes)`, because the edges are in `nodes`: the type of the list would depend on the list. Two ways lead out of that:

| | An edge is | A new node | Reading an edge |
| --- | --- | --- | --- |
| **A number, and the graph has a proof** | `ℕ`, with `links: ∀ node ∈ nodes, ∀ k ∈ node.next, k < nodes.len()` beside it | the other nodes stay as they are, and `links` is proved again | `g.next(i)` gives a `List<Index(g.nodes)>` |
| **A place below a count** | `Below(n)`, and the graph has `n` nodes | each edge gets the type `Below(n + 1)`, so the program goes through all of them | gives a place by itself |

I recommend the first. It is also how the ring in [the ownership design](../language/ownership-k1-design.md#4-things-that-arent-trees) is written. Users of the graph see only places: `add` and `link` take them, and `next` gives them. So `walk` goes along edges without any test.

## 3. What happens to a place when the list changes

An operation says once what it does. This is `insert_at`:

```heather
inst fn insert_at_step({ xs: List<A> }, { g: Gap(xs) }, { x: A }) → Index::Step(xs, xs.insert_at(g, x)) {
    Index::Step {
        kept: λ i => Unit,
        to: λ i => if i < g.at { i } else { i + 1 },
        item: λ i y => y,
        same: λ i y k h => (nth_insert_at(xs, g, x, i)).trans(h),
    }
}
```

- `kept`: which places are still there. Here all are (`Unit` is always true). For `remove_at(k)` it is all but `k`.
- `to`: where a place goes.
- `item`: what is there now, if it was `y` before. For `xs[k] := x` it is `x` at `k`, and `y` elsewhere.
- `same`: the proof of this.

| Operation | `kept` | `to` | `item` |
| --- | --- | --- | --- |
| `xs ++ ys` | all | stays | the same |
| `insert_at(g, x)` | all | one further from `g` on | the same |
| `xs[k] := x`, `replace(k, x)` | all | stays | `x` at `k` |
| `remove_at(k)` | all but `k` | one back after `k` | the same |

**`i.follow()`** goes from any list to any later one. Heather finds the operations in between by looking at how the new list was made, and joins their steps. The theorem `i.followed(ys := …)` says what is there now: the same item, or what was written there.

If a place may be gone, `follow` needs a proof, and `by ground` finds it from a test in scope:

```heather
let xs := from.remove_at(k);
if i.at = k.at {
    0
} else {
    let j: Index(xs) := i.follow();
    xs[j]
}
```

Without the test it is refused, with the case that is missing:

```
error: `i.follow` needs `Index::Follows::then<Nat, xs, xs, xs.remove_at(k)>.way.kept(i.at)`. Nothing in scope proves it, nor does `by ground`:
ground: can't prove `Empty`
  k.at := i.at
```

The end is good, and the first line isn't. It should say `¬(i.at = k.at)`.

**Is this too opaque?** That was the worry. I see it this way:

- One *writes* `follow` where a place moves on. So one sees in the program that something happens there. A place never changes silently.
- What an operation does stands in one place, next to the operation, and reads like the table above.
- An operation that says nothing about places is refused: "there is no instance of `Index::Follows<Nat>(xs, xs.rev())`".

**What it can't do:** it sees only operations that stand in the type of the new list. If the list comes out of a loop or of another function `f(xs)`, `f` has to say its own step. That is right, since nobody else knows it, but it is work for each function. [The graph](../../examples/index-sketch/graph.hthr) does so for `add`, in one line.

**One step for each function.** The search for instances takes the first step that fits and doesn't come back. So there is one for `xs` in `xs ++ ys`, and none for `ys`. There is none for `[x, ..xs]` either, since many lists compute to that.

`follow` is there for ℕ only. In a word, a place could get too large by an insertion, and no compiled program has wanted it yet.

## 4. The trap: still inside, and another item

```heather
fn still_inside(xs: List<ℕ>, i: Index(xs)) → ℕ {
    let now := xs.insert_at(Gap::of(xs, 0), 0);
    now[i]
}
```

`i` belongs to `xs`, and not to `now`. The number is still inside, but the item *before* the one that `i` was for stands there. This is refused:

```
error: this position is one in `xs`, and here it is used for `xs.insert_at(Gap::of(xs, 0), 0)`. `i.follow()` is what became of a position `i` in a list that has changed
```

The library says so with `within := λ ys i => ys = xs`. Heather accepts it if the two lists are the same by computing, or if a hypothesis says that they are equal.

So there are two kinds of access, and one sees which is meant: `xs[3]` with a number needs `3 < xs.len()`, and `xs[i]` with an index needs the right list.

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

`omega` reads `C.within(xs, i)` as `i < xs.len()` where it knows that `C` is a list. The library has the type for lists alone so far.

**The name for maps.** `Index(m)` is odd for a map, because nothing is counted. `k: Key(m)` says what it is: a key that is in `m`. I would make it a second name and not a second type:

```heather
fn Key<K: Route, V>(m: TrieMap<K, V>) → Sort { Index(m) }
```

A matrix has two numbers in one index, and `Index(A)` is what mathematics calls it. `Gap` exists only for what has an order: lists, and not maps or matrices.

## 6. References

A reference is a place together with the right to look there. So the two belong together, but they aren't the same thing:

| | `i: Index(xs)` | `r: &{xs} A` |
| --- | --- | --- |
| What it is | a value. One can copy and store it | a right that ends |
| While it lives, `xs` | may change, also by a `push` that moves everything in memory | may not change, or not move |
| After a change | `i.follow()` | gone |
| When the program runs | a word, `Index(xs, u64)`, and an addition at each access | an address |
| It can be stored inside `xs` | as a number with a proof, as in the graph | no |

From one to the other: `&xs[i]` makes a reference of a place, and gives up nothing, since the place is still there. A reference could give its place back (`r.place()`), if the type of `r` keeps the number.

So my answer to "a relation to `&{xs} blah`" is: **a place is what is left of a reference when the borrow ends.** Where Rust makes one choose between a reference that blocks `xs` and a number that can be wrong, `Index(xs)` is a number that can't be wrong.

`Spot(t)` of the ownership design is something third. It says that a place is still *free*, and it can be used once. It isn't an `Index`, since nothing is there yet. It is closer to a `Gap` together with the right to fill it.

## 7. What the language lacks

- [`i.followed()` finds the wrong list](../../issues/instance-chosen-before-its-type.md) unless one writes `ys := …`. A person would think that the goal says it.
- [Small gaps](../../issues/small-gaps-met-in-the-index-sketch.md): the length of `[x, ..xs ++ ys]`, proofs in bars that one has to name first, and the first line of the message in section 3.

Repaired for this:

- A place can belong to one list ([issue](../../issues/an-index-reads-only-its-own-list.md)).
- `omega` reads the field of a known instance, such as `toNat` of `Natural<u64>`.
- A theorem for `omega` that mentions an instance without a name wasn't found in other files. Neither was one with a left-out default in it.
- `omega` took `(e: T)` and `e` for two numbers ([issue](../../issues/omega-and-a-word-with-its-type.md)), and `ground` could leave a value out of a proof, which the kernel then refused.

## 8. What comes next

- **`Key(m)` for maps**, once a program has a key that it knows to be in `m` and looks it up more than once.
- **The type for all containers** ([section 5](#5-one-type-for-all-that-has-places)), once a second container needs it.
- `LineAt(text, p)` and the searches of [the text library](../../lib/std/text/find_word.hthr) give a word and say in a theorem that it is inside, or `n` for "nowhere". `Option<Index(xs, u64)>` would say both in the type. They are in use and being worked on, so I left them.
