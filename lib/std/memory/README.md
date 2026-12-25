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
| [vec/room.hthr](vec/room.hthr) | a block, its room and a length | the same vector as it lies in memory, and what a compiled program writes today. Whoever cares about room can speak of it: `squares_ask_once` in [programs.hthr](vec/room/programs.hthr) |
| [vec/raw.hthr](vec/raw.hthr) | the same with its length and its room in ℕ | each method does what the one of `Vec` does, without a condition: `view_push`, and one for each other method. It will stand in the place of a `Vec` in a compiled program ([the plan](../../../docs/native/push-to-memory.md#vec-in-the-source)) |
| [vec/through.hthr](vec/through.hthr) | theorems about loops | if each round can swap places with a function, such as `view`, so can the whole loop. One for each form that a `for` becomes |
| [buffer.hthr](buffer.hthr) | a list with at most `n` items | `b.push(x)` takes a proof that there is room, which `omega` finds after `if b.len() < n` |
| [slots.hthr](slots.hthr) | `n` slots, each written or not | written in any order. Reading one takes a proof that it was written, since nobody remembers |
| [marked.hthr](marked.hthr) | the same | with a mark for each slot, so a program can ask |
| [table.hthr](table.hthr) | a finite map, `t.map()` | a hash table with a fixed size, `Table<K, V, homes, room>`. It never moves |
| [hash_map.hthr](hash_map.hthr) | a finite map, `m.map()` | a hash table that grows and shrinks |
| [hash.hthr](hash.hthr) | | `Hash<K>`: a word for each key. No seed, so a program does the same each time |

## Where a list lies

A program that is written for any `M: Memory` ([memory.hthr](memory.hthr)) doesn't know what it gets its blocks from. There are three:

| | What it is | When it says no |
| --- | --- | --- |
| [growing](memory/growing.hthr) | asks Linux when it has no room left | Linux refused (`Out_of_memory`) |
| [watched](memory/watched.hthr) | any of these, and it writes down what it is asked for. For theorems about how often a program asks | as the one in it |
| [fixed](memory/fixed.hthr) | a room whose size never changes | the requests need more pages than there are (`Fixed::Short`) |
| [arena](memory/arena.hthr) | each block right behind the last one, and nothing is given back before the end | all that was ever taken is more than the room |

How a `Vec` lies there, and what `push` does, is in [vec](vec): `Lies::push` in [right.hthr](vec/right.hthr) is the theorem, for any of them. [The primes](examples/primes.hthr) are a program with such a list. In a room of 16 pages it always has enough ([in_room](examples/primes/in_room.hthr)). With Linux it prints all of them, or the beginning, and then Linux refused ([from_linux](examples/primes/from_linux.hthr)). [Another one](examples/backwards.hthr) keeps all that it reads and prints it backwards.

A program with more than one list needs to know that the others are still there when one grows. [among.hthr](vec/among.hthr) says it: `Now::push`, `Now::give_back`, and `Pushed::other` for another list.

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
| `Shelves` | on Linux, which gives a page another address, with what it holds (`mremap`). [shelves.hthr](heap/shelves.hthr) assumes only that a call changes no page but those that it names. If Linux refuses, the block is right too |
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

[pages.hthr](heap/pages.hthr) and [room.hthr](heap/room.hthr) are the program, and say what it costs. [contract.hthr](heap/contract.hthr) has the promises, [state.hthr](heap/state.hthr) and [limit.hthr](heap/limit.hthr) keep them, and [examples.hthr](heap/examples.hthr) runs it. [in_place.hthr](heap/in_place.hthr) reads and writes single words of a block, which is what a compiled program does.

The next section has a program on it. Another one is `six_runs` in [memory.hthr](../../../examples/compiler-sketch/memory.hthr).

To find a page, it looks at 2 words of the table for up to 16 MiB, and at 65 for 1 GiB ([how long that takes](../../../issues/heap-looks-at-every-page.md)).

**What it can't do yet:** ask Linux for more memory. And the machine code for the two calls of `Shelves` isn't there ([what it needs](../../../issues/heap-asks-linux-to-move-pages.md)).

## A server in 1 MiB

`import std::memory::store;` has a program on the heap: a server that keeps numbers under keys. All of its memory is one piece, 256 pages of 4096 bytes.

```heather
fn Store::answer(self: &mut Store(H, s0), r: Request) → Reply {
    match r {
        get(k) => done(self.get(k)),
        set(k, v) => self.set(k, v),
        remove(k) => done(self.remove(k))
    }
}

// Gives `k` the value `v`. The table grows if it must. If it can't, the answer is `busy`,
// and nothing has changed.
fn Store::set(self: &mut Store(H, s0), k, v: u64) → Reply {
    if room: self.has_room(k) = true { done(self.put(k, v, room)) } else { self.set_larger(k, v) }
}
```

The table is one block of the heap. For a new key without room it takes a block twice as large, moves its entries there, and gives the old block back. If the heap has no such block, the reply is `busy`, and the server goes on. `server_right` in [fixed.hthr](store/fixed.hthr) says what one can rely on, for any list of requests:

- Each reply is what a finite map would give, one request after the other.
- `busy` comes only for a new key, and only when the table has 6144 entries or more. Changing a key that is there, reading and removing always work.
- At the end the heap has every block back.

**Why 6144?** The table grows from 21 words to 42, 84 and so on. For the step to 43,008 words both blocks have to be there, 42 pages and 84, and with the small blocks from the beginning the heap needs 130. It has 251 beside its own table. So this step never fails, and then there is room for 6144 entries. The next step would need 84 pages and 168, and 252 is one too many.

This holds if somebody can put pages side by side. `linux_server_right` is the server with Linux doing that, whatever Linux answers. Without anybody it would depend on where the free pages are.

| | |
| --- | --- |
| [rows.hthr](store/rows.hthr) | a slot as three words: which home, the key and the value |
| [steps.hthr](store/steps.hthr), [table.hthr](store/table.hthr) | the loops, on words alone |
| [means.hthr](store/means.hthr), [moving.hthr](store/moving.hthr) | they do what `Table` does, so its finite map carries over |
| [store.hthr](store/store.hthr), [growing.hthr](store/growing.hthr) | the table on a heap, for any heap that keeps the promises of `Heap` |
| [server.hthr](store/server.hthr), [fixed.hthr](store/fixed.hthr) | the server, and the 1 MiB |
| [examples.hthr](store/examples.hthr) | the server on a heap of two pages, where the fourth key is refused, and of three, where it isn't |

**What it can't do yet:** run. `heather build` can't make machine code of it, since the program is written with lists for the words of a block. Reading a block in place needs the lending that is [being designed](../../../docs/language/ownership-k1-design.md). It never shrinks, which would be [a choice of its own](../../../docs/native/memory-design.md).

## What isn't proved

- **How long a search is.** It goes on until it finds the key or a place where the key would have to be. With a good hash that is a few slots. Nothing here says how good the hash is.
- **That nobody makes it slow.** The hash has no seed. Somebody who can choose the keys can choose many with the same home, and then each search goes over all of them. For such keys take a tree, which only needs `Compare`.
- **Everything twice.** Heather has a fast kernel and a small one that checks it. The small one gets 5 million steps for each theorem, and some of them don't finish: about the hash tables ([why](../../../issues/small-kernel-opens-structures-first.md)), and most about the heap and the server on it ([why](../../../issues/small-kernel-doubles-its-work-with-each-bit.md)). [Their names](../../../crates/k1-cli/tests/unfinished/std.txt). Those rest on the fast kernel alone.
- **Anything about bytes.** That a `Vec` is a pointer, a length and room, and that `push` moves it when it is full, is step 4 of the [order of work](../../../docs/native/memory-design.md#15-the-order-of-work).

## Around it

- [lib/std/data/hash](../data/hash) has five older structures. Each one shows an algorithm, with numbers as keys and values.
- `lib/std/data/list/buffer.hthr` has another `Buffer`: [two types with one name](../../../issues/two-buffers.md).
- What stood in the way here: [functions that take proofs](../../../issues/equation-of-a-function-with-proof-arguments.md), [theorems about `Compare` at a known type](../../../issues/compare-at-a-known-type.md), [an `if` that uses its test](../../../issues/rules-for-an-if-that-uses-its-test.md) and [`rw` and open universes](../../../issues/rw-leaves-a-place-whose-universe-is-open.md).
