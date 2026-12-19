//! Shared import ordering for file loaders and in-memory sessions.

/// Compute strongly connected components of a directed dependency graph
/// (`edges[u]` lists the dependencies of `u`) via Tarjan's algorithm,
/// returning SCCs in topological order (dependencies first, dependents after).
/// Each SCC's member indices are sorted canonically by `(names[i], i)`.
pub fn tarjan_sccs(node_count: usize, edges: &[Vec<usize>], names: &[&str]) -> Vec<Vec<usize>> {
    struct State<'a> {
        edges: &'a [Vec<usize>],
        names: &'a [&'a str],
        next_index: usize,
        index: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        st.index[v] = Some(st.next_index);
        st.lowlink[v] = st.next_index;
        st.next_index += 1;
        st.stack.push(v);
        st.on_stack[v] = true;

        for &w in &st.edges[v] {
            if st.index[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                st.lowlink[v] = st.lowlink[v].min(st.index[w].expect("indexed"));
            }
        }

        if st.lowlink[v] == st.index[v].expect("indexed") {
            let mut scc = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            scc.sort_by(|&a, &b| st.names[a].cmp(st.names[b]).then_with(|| a.cmp(&b)));
            st.sccs.push(scc);
        }
    }

    let mut st = State {
        edges,
        names,
        next_index: 0,
        index: vec![None; node_count],
        lowlink: vec![0; node_count],
        on_stack: vec![false; node_count],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..node_count {
        if st.index[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    st.sccs
}
