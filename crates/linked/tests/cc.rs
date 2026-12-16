#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use heather_linked::cc::{solve, solve_flat, CCNode, CCProofEdge, CCState, CCVerdict, NONE};

/// Verify that the emitted proof edges actually form a valid undirected proof graph
/// connecting `src` to `dst`, with every `Cong(p, q)` sub-obligation also connected
/// and every `CtorInj(c1, c2, field)` parent equality connected!
fn verify_explanation(nodes: &[CCNode], eqs: &[(u64, u64)], edges: &[CCProofEdge], src: u64, dst: u64) {
    // Check connectivity in undirected graph of edges
    fn connected(n: usize, edges: &[CCProofEdge], a: u64, b: u64) -> bool {
        if a == b {
            return true;
        }
        let mut vis = vec![false; n];
        let mut stack = vec![a as usize];
        vis[a as usize] = true;
        while let Some(u) = stack.pop() {
            if u == b as usize {
                return true;
            }
            for e in edges {
                let next = if e.edge_u == u as u64 {
                    Some(e.edge_v as usize)
                } else if e.edge_v == u as u64 {
                    Some(e.edge_u as usize)
                } else {
                    None
                };
                if let Some(v) = next {
                    if !vis[v] {
                        vis[v] = true;
                        stack.push(v);
                    }
                }
            }
        }
        false
    }

    assert!(
        connected(nodes.len(), edges, src, dst),
        "edges {edges:?} do not connect {src} to {dst}"
    );
    for e in edges {
        match e.kind {
            1 => {
                let (el, er) = eqs[e.arg_a as usize];
                if e.dir == 0 {
                    assert_eq!((e.edge_u, e.edge_v), (el, er));
                } else {
                    assert_eq!((e.edge_v, e.edge_u), (el, er));
                }
            }
            2 => {
                let p = e.arg_a;
                let q = e.arg_b;
                let np = nodes[p as usize];
                let nq = nodes[q as usize];
                assert_eq!(np.kind, 1);
                assert_eq!(nq.kind, 1);
                assert!(connected(nodes.len(), edges, np.left, nq.left), "missing cong left {p} vs {q}");
                assert!(connected(nodes.len(), edges, np.right, nq.right), "missing cong right {p} vs {q}");
            }
            3 => {
                let c1 = e.arg_a;
                let c2 = e.arg_b >> 16;
                assert!(connected(nodes.len(), edges, c1, c2), "missing ctor_inj parent {c1} vs {c2}");
            }
            other => panic!("unexpected edge kind {other}"),
        }
    }
}

#[test]
fn cc_transitivity_and_explain() {
    // 0: a, 1: b, 2: c, 3: d; eqs: a=b, b=c, c=d; target: a=d
    let nodes = [CCNode::atom(); 4];
    let eqs = [(0, 1), (1, 2), (2, 3)];
    let verdict = solve(&nodes, &eqs, &[], Some((0, 3))).unwrap();
    match verdict {
        CCVerdict::Proved { edges } => {
            assert_eq!(edges.len(), 3);
            verify_explanation(&nodes, &eqs, &edges, 0, 3);
        }
        other => panic!("expected Proved, got {other:?}"),
    }
}

#[test]
fn cc_higher_order_binary_congruence() {
    // 0: f, 1: g, 2: a, 3: b, 4: f(a), 5: g(b)
    // Given f = g and a = b, prove f(a) = g(b)
    let nodes = [
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::app(0, 2),
        CCNode::app(1, 3),
    ];
    let eqs = [(0, 1), (2, 3)];
    let verdict = solve(&nodes, &eqs, &[], Some((4, 5))).unwrap();
    match verdict {
        CCVerdict::Proved { edges } => {
            verify_explanation(&nodes, &eqs, &edges, 4, 5);
        }
        other => panic!("expected Proved, got {other:?}"),
    }
}

#[test]
fn cc_multi_arg_curried_congruence_chain() {
    // f(a, b) = f(c, d) where a = x = c and b = d, curried as App(App(f, a), b)
    // 0: f, 1: a, 2: x, 3: c, 4: b, 5: d, 6: App(f, a), 7: App(6, b), 8: App(f, c), 9: App(8, d)
    let nodes = [
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::app(0, 1),
        CCNode::app(6, 4),
        CCNode::app(0, 3),
        CCNode::app(8, 5),
    ];
    let eqs = [(1, 2), (2, 3), (4, 5)];
    let verdict = solve(&nodes, &eqs, &[], Some((7, 9))).unwrap();
    match verdict {
        CCVerdict::Proved { edges } => {
            verify_explanation(&nodes, &eqs, &edges, 7, 9);
        }
        other => panic!("expected Proved, got {other:?}"),
    }
}

#[test]
fn cc_ctor_injectivity_and_congruence() {
    // Pair(a, b) = Pair(c, d) => f(b) = f(d)
    // 0: Pair, 1: a, 2: b, 3: c, 4: d, 5: f,
    // 6: App(Pair, a), 7: Pair(a, b) [ctor ty=0, tag=0, arity=2],
    // 8: App(Pair, c), 9: Pair(c, d) [ctor ty=0, tag=0, arity=2],
    // 10: f(b), 11: f(d)
    let nodes = [
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::app(0, 1),
        CCNode::ctor_app(6, 2, 0, 0, 2),
        CCNode::app(0, 3),
        CCNode::ctor_app(8, 4, 0, 0, 2),
        CCNode::app(5, 2),
        CCNode::app(5, 4),
    ];
    let eqs = [(7, 9)];
    let verdict = solve(&nodes, &eqs, &[], Some((10, 11))).unwrap();
    match verdict {
        CCVerdict::Proved { edges } => {
            verify_explanation(&nodes, &eqs, &edges, 10, 11);
        }
        other => panic!("expected Proved, got {other:?}"),
    }
}

#[test]
fn cc_ctor_disjointness_conflict() {
    // 0: None (ty=0, tag=0), 1: Some, 2: x, 3: Some(x) (ty=0, tag=1, arity=1), 4: y
    // Given y = None and y = Some(x) -> CtorDisjoint(0, 3)
    let nodes = [
        CCNode::ctor_atom(0, 0),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::ctor_app(1, 2, 0, 1, 1),
        CCNode::atom(),
    ];
    let eqs = [(4, 0), (4, 3)];
    let verdict = solve(&nodes, &eqs, &[], None).unwrap();
    match verdict {
        CCVerdict::Conflict { conflict_kind: 2, conflict_a, conflict_b, edges } => {
            verify_explanation(&nodes, &eqs, &edges, conflict_a, conflict_b);
        }
        other => panic!("expected CtorDisjoint conflict, got {other:?}"),
    }
}

#[test]
fn cc_neq_clash_conflict() {
    // a = b, f(a) != f(b) -> NeqClash(0)
    let nodes = [
        CCNode::atom(),     // 0: f
        CCNode::atom(),     // 1: a
        CCNode::atom(),     // 2: b
        CCNode::app(0, 1),  // 3: f(a)
        CCNode::app(0, 2),  // 4: f(b)
    ];
    let eqs = [(1, 2)];
    let neqs = [(3, 4)];
    let verdict = solve(&nodes, &eqs, &neqs, None).unwrap();
    match verdict {
        CCVerdict::Conflict { conflict_kind: 1, conflict_a: 0, edges, .. } => {
            verify_explanation(&nodes, &eqs, &edges, 3, 4);
        }
        other => panic!("expected NeqClash(0), got {other:?}"),
    }
}

#[test]
fn cc_sat_and_on_demand_explain_mode1() {
    // 0: f, 1: a, 2: b, 3: c, 4: f(a), 5: f(b)
    // Given a = b, target f(a) = c is SAT, then on-demand explain_pair(4, 5) succeeds via mode = 1!
    let nodes = [
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::atom(),
        CCNode::app(0, 1),
        CCNode::app(0, 2),
    ];
    let eqs = [(1, 2)];
    let (mut state, verdict) = CCState::run(&nodes, &eqs, &[], Some((4, 3))).unwrap();
    match verdict {
        CCVerdict::Sat { reps } => {
            assert_eq!(reps[4], reps[5]);
            assert_ne!(reps[4], reps[3]);
        }
        other => panic!("expected Sat, got {other:?}"),
    }
    assert!(state.explain_pair(4, 3).is_none());
    let edges = state.explain_pair(4, 5).expect("expected mode=1 explanation for f(a)=f(b)");
    verify_explanation(&nodes, &eqs, &edges, 4, 5);
}

#[test]
fn cc_solve_flat_roundtrip() {
    // Flat-word interface used by Req::CCSolve
    let words = vec![
        4, 2, 0, 0, 3, // n_nodes=4, n_eqs=2, n_neqs=0, target=(0, 3)
        0, 0, 0, 0, 0, 0, // node 0
        0, 0, 0, 0, 0, 0, // node 1
        0, 0, 0, 0, 0, 0, // node 2
        0, 0, 0, 0, 0, 0, // node 3
        0, 1,             // eq 0: 0 = 1
        1, 3,             // eq 1: 1 = 3
    ];
    match solve_flat(&words).unwrap() {
        CCVerdict::Proved { edges } => assert_eq!(edges.len(), 2),
        other => panic!("expected Proved, got {other:?}"),
    }
    // Also test NONE target
    let words_sat = vec![
        2, 0, 0, NONE, NONE,
        0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0,
    ];
    match solve_flat(&words_sat).unwrap() {
        CCVerdict::Sat { reps } => assert_eq!(reps, vec![0, 1]),
        other => panic!("expected Sat, got {other:?}"),
    }
}

// Same one-node equation as owned_pin_cc_tests.hthr. Check all words,
// including the work queue, in both modes of the public entry.
#[test]
fn cc_source_example_keeps_the_full_buffer() {
    let mut input = [0u64; 43];
    input[1] = 1;
    input[2] = 1;
    input[9] = 8;
    input[13] = 36;
    input[15..18].copy_from_slice(&[41, 1, 1]);
    let mut expected = input;
    expected[9] = 0;
    let mut explain = input;
    assert_eq!(heather_linked::cc::solve_words(&mut explain, 1), 0);
    assert_eq!(explain, expected);

    expected[0] = 1;
    expected[18..20].copy_from_slice(&[1, 1]);
    expected[38] = 1;
    assert_eq!(heather_linked::cc::solve_words(&mut input, 0), 1);
    assert_eq!(input, expected);
}
