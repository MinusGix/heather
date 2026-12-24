# Graphs

`import std::graph;` brings all of it. A graph is a finite set of nodes and a finite set of edges, for any type of nodes that can
be compared. So two graphs with the same nodes and edges are equal, and everything here can be computed.

```heather
import std::graph;

// 0 → 1 → 2 → 1, 2 → 3
fn walk → Graph<ℕ> {
    let edges := FinSet::of([(0, 1), (1, 2), (2, 1), (2, 3)]);
    Graph::of(FinSet::of([0, 1, 2, 3]), λ a b => edges.has((a, b)))
}

theorem there: Reaches(walk, 0, 3) { (walk.has_reach(0, 3)).mp(Refl()) }

theorem not_back: ¬Reaches(walk, 3, 0) { λ way => impossible_ft((walk.has_reach(3, 0)).mpr(way)) }

theorem around: walk.loop(0, 1) = FinSet::of([1, 2]) { Refl() }
```

Each notion has two sides. A **claim** says what it means, always about paths: `Reaches(g, a, b)`, `Dominates(g, s, a, b)`, `Live(code, a, r)`.
A **function** computes it, and a theorem says that both are the same: `has_reach`, `iff_cut`, `has_live`. Proofs use the claim, programs the function.
`if Reaches(g, a, b) { … }` works too.

| File | What is there |
| --- | --- |
| [graph.hthr](graph.hthr) | `Graph`: `edge`, `next`, `reverse`, `keep`, and `Graph::of(nodes, edge)` |
| [path.hthr](path.hthr) | `Path(g, a, via, b)` and `Reaches(g, a, b)`. A path can be made to visit no node twice (`Path::simple`) |
| [solve.hthr](solve.hthr) | `x = f(x)`, solved by repeated steps: the result is the least solution. `FinSet::least` for sets |
| [reach.hthr](reach.hthr) | `g.reach(a)`, the nodes that can be reached |
| [search.hthr](search.hthr) | Depth-first search: `g.postorder(s)` and `g.reverse_postorder(s)` |
| [topological.hthr](topological.hthr) | `Acyclic(g)`, and `g.topological_order()`, which is one exactly if there is no cycle |
| [component.hthr](component.hthr) | Strongly connected components, and the graph of the components, which has no cycles |
| [dominates.hthr](dominates.hthr) | `a` dominates `b` if every path from the start to `b` goes through `a`. The dominators of a node form a line |
| [dominator_tree.hthr](dominator_tree.hthr) | `g.dominator_tree(s)`: the immediate dominator of each node, by the algorithm of Cooper, Harvey and Kennedy |
| [loop.hthr](loop.hthr) | Loops, their heads, and how deep a node is inside of them. Two loops are apart, or one lies inside the other |
| [flow.hthr](flow.hthr) | What holds at a node, from what holds after it: `flow.solve(n)`, for any values with a join |
| [live.hthr](live.hthr) | Live variables, as an example of that |
| [weighted.hthr](weighted.hthr) | Edges with a cost, and `Distance(g, a, b, d)` |
| [shortest.hthr](shortest.hthr) | `g.distances(s)`: the distance from `s` to every node that a path leads to, by Dijkstra's algorithm. Not in `std::graph`, import it on its own |
| [spanning.hthr](spanning.hthr) | `Undirected(g)`, and what a spanning graph and a forest are |
| [link.hthr](link.hthr) | Lists of edges that can be walked both ways, and what they connect: `f.label(x) = f.label(y)` |
| [kruskal.hthr](kruskal.hthr) | `g.spanning_forest()`: what connects everything and costs the least, by Kruskal's algorithm. Import it on its own, as the next one |
| [ways.hthr](ways.hthr) | The way between two nodes in that forest, from a union-find |
| [examples.hthr](examples.hthr) | A small program with two loops, and most of this computed for it. Tasks that wait for others. Roads between four towns |

## Equations over a graph

What holds at a node often follows from what holds after it. A `Flow` says how, for values of any type with a smallest one and a join:

```heather
fn flow(code: Code<V, R>) → Flow<V, FinSet<R>> {
    Flow {
        graph: code.graph,
        pass: λ a after => code.reads(a) | (after - code.writes(a)),
        mono: …,
    }
}
```

- `solve_le`: `flow.solve(n)` is below every solution.
- `solve_eq`: with enough steps it is a solution, if values can't grow forever. The theorem says how many steps are enough.
- `along_le`: a solution covers every path, although there can be infinitely many.
- `solution_of_step`: a table from anywhere else, a guess or a faster algorithm, is a solution if one step doesn't raise it. So a compiler
  can guess what holds in every round of a loop and have it checked.

For what follows from the nodes *before*, such as which values can arrive, take `code.graph.reverse()`.

## Loops

An edge from `a` back to `h` makes a loop if `h` dominates `a`. In a graph with circles that have two ways in, those circles have no
head, and `g.loop(s, h)` doesn't see them. `g.component(a)` does. `Graph::nested` holds in every graph.

## What should be replaced later

- **Dijkstra's algorithm** finds distances and not the paths. It asks for `g.next(a)`, which looks at every node of the graph, where a list of edges for
  each node would be read at once.
- **Kruskal's algorithm** asks for the labels of both ends of each edge, and a label is found by going through all chosen edges. With a union-find it takes a few steps for each edge, and
  [std::cost::kruskal](../cost/kruskal.hthr) proves that it finds the same edges, for nodes that are numbers. [Machine code](../../../issues/spanning-forest-as-machine-code.md) is one step more.
- **`std::order::fixpoint`** does what `solve.hthr` does, for finite types with a listed set of values. `Domain` covers that too.

These algorithms are written to be proved. `reach` looks at every pair of nodes in each step, and `search` keeps what it has seen in a list. A fast one,
with bit sets and arrays, is right if it gives the same result.

## Credits

The dominator algorithm is from Cooper, Harvey and Kennedy, *A Simple, Fast Dominance Algorithm* (2001). That edges back to a dominator make loops is from Hecht and Ullman. A relation
such as `Search`, so that proofs don't have to speak of a bound, is known from Bove and Capretta's way to define partial functions. No text or code was copied.
