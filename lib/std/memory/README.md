# Memory that a program holds

`import std::memory;` brings all of it. The [memory design](../../../docs/native/memory-design.md) says where the room comes from and what happens when there is none left. Nothing here needs a compiler:
each type has a plain value, and the theorems say what each operation does with it.

```heather
import std::memory;

// How often each word occurs.
fn count_words<K: Hash + Compare>(words: List<K>) → HashMap<K, Nat> {
    let mut m := HashMap::new;
    for word in words {
        m.count_in(word);       // one more than there was
    }
    m
}

theorem any_order<K: Hash + Compare>({ words, others: List<K> }, same: Perm(K, words, others)): count_words(words) = count_words(others)
```

The last line is an equation of two tables, slot by slot. [examples.hthr](examples.hthr) has `count_in` and the proof.

| File | Its value | |
| --- | --- | --- |
| [vec.hthr](vec.hthr) | a list | grows at its end. How much room it has can't be seen: `Vec::with_room(100) = Vec::new` |
| [buffer.hthr](buffer.hthr) | a list with at most `n` items | `b.push(x)` takes a proof that there is room, which `omega` finds after `if b.len() < n` |
| [slots.hthr](slots.hthr) | `n` slots, each written or not | written in any order. Reading one takes a proof that it was written, since nobody remembers |
| [marked.hthr](marked.hthr) | the same | with a mark for each slot, so a program can ask |
| [table.hthr](table.hthr) | a finite map, `t.map()` | a hash table with a fixed size, `Table<K, V>(homes, room)`. It never moves |
| [hash_map.hthr](hash_map.hthr) | a finite map, `m.map()` | a hash table that grows and shrinks |
| [hash.hthr](hash.hthr) | | `Hash<K>`: a word for each key. No seed, so a program does the same each time |

The rest is how the tables are proved. [layout.hthr](layout.hthr) says on lists where each entry goes, [probing.hthr](probing.hthr) goes over the slots and does what the lists say, and [moving.hthr](moving.hthr) moves a table into one of another size.

## Where an entry goes

Each key has a home, `hash(k) % homes`. The entries stand in the order of their homes, and of their keys where the homes are the same. Each one is at home, or right after the one before it:

```
home   0   1   2   3   4   5   6   7 | room
       .   .   a   b   c   .   .   f   g
                       2 3 3           7 7      the homes of a, b, c, f and g
```

So where the entries are follows from which entries there are. Nothing remembers in which order they came. `remove` closes the gap instead of leaving a mark behind, which is why a table never fills up with old marks.

`Table::ext` and `HashMap::ext` say this: two tables with the same map are the same. So whatever an operation costs, it can only depend on the entries and the size.

## The heap

`import std::memory::heap;` is where compiled programs will get their blocks from. It is a program in Heather too, over a piece of memory that somebody hands to it. Nobody has to know it to use a `Vec`.

```heather
let mut h := Room::mk(Pages::new(words, room, region), Alone::mk());   // 4 pages of 512 words
let a := h.take(3);       // Some(512)
let b := h.take(3);       // Some(515)
h.give(515, 3);           // with the size that it was asked for
let c := h.take(3);       // Some(515) again
let d := h.take(700);     // Some(1024): two pages
```

```
page     0       1                 2          3
         table   aaaccc...         dddddddddd ddd......
                 blocks of 3       one block of 700
```

Sizes are rounded up to one of 17 classes, and a page has blocks of one class. When all of them are given back, the page is free for any class. More than 512 words are whole pages.

**What if two pages are free, but not side by side?** Then somebody has to put them there. That is a `Mover`, the second part of the heap:

| | |
| --- | --- |
| On Linux | `mremap` gives a page another address, and what it holds goes along. The assumption is one sentence in [mover.hthr](heap/mover.hthr). The calls themselves aren't written yet |
| `Alone` | for a heap that has nothing but its own memory. It moves nothing, so such a block is refused |

With a mover for as many pages as the heap has, only the number of free pages counts. It doesn't matter where they are.

| | |
| --- | --- |
| `take_right`, `give_right` | a new block has no word in common with the others, or the heap is full. Nobody else's block changes |
| `new_right` | a new heap is right whatever its memory held |
| `Whole` | the same for blocks of any size, and what is elsewhere |
| `heap(count)` | it keeps the promises of `Heap`, which programs rely on |
| `limit(count)`, `new_pages` | how many pages are always enough for a list of requests |
| `take_same` | which block one gets depends only on what is in use |
| `pages_less` | a program that never holds more doesn't need more pages. [One run says less](../../../docs/native/ran-out.md#a-box-that-nobody-uses) |

[pages.hthr](heap/pages.hthr) and [room.hthr](heap/room.hthr) are the program, and say what it costs. [contract.hthr](heap/contract.hthr) has the promises, [state.hthr](heap/state.hthr) and [limit.hthr](heap/limit.hthr) keep them, and [examples.hthr](heap/examples.hthr) runs it.
A whole program on it is `six_runs` in [memory.hthr](../../../examples/compiler-sketch/memory.hthr).

**What it can't do yet:** [find a page quickly](../../../issues/heap-looks-at-every-page.md) when there are very many, and ask Linux for more memory.

## What isn't proved

- **How long a search is.** It goes on until it finds the key or a place where the key would have to be. With a good hash that is a few slots. Nothing here says how good the hash is.
- **That nobody makes it slow.** The hash has no seed. Somebody who can choose the keys can choose many with the same home, and then each search goes over all of them. For such keys take a tree, which only needs `Compare`.
- **Everything twice.** Heather has a fast kernel and a small one that checks it. The small one gets 5 million steps for each theorem, and some of them don't finish: 71 about the hash tables ([why](../../../issues/small-kernel-opens-structures-first.md)) and 134 about the heap ([why](../../../issues/small-kernel-opens-numbers-under-succ.md)). Those rest on the fast kernel alone.
- **Anything about bytes.** That a `Vec` is a pointer, a length and room, and that `push` moves it when it is full, is step 4 of the [order of work](../../../docs/native/memory-design.md#15-the-order-of-work).

## Around it

- [lib/std/data/hash](../data/hash) has five older structures. Each one shows an algorithm, with numbers as keys and values.
- `lib/std/data/list/buffer.hthr` has another `Buffer`: [two types with one name](../../../issues/two-buffers.md).
- What stood in the way here: [functions that take proofs](../../../issues/equation-of-a-function-with-proof-arguments.md), [theorems about `Compare` at a known type](../../../issues/compare-at-a-known-type.md), [an `if` that uses its test](../../../issues/rules-for-an-if-that-uses-its-test.md) and [`rw` and open universes](../../../issues/rw-leaves-a-place-whose-universe-is-open.md).
