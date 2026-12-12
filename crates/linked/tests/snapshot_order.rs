//! Native snapshot ordering against a recursive reference on small graphs.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use heather_linked::snapshot::postorder;

#[test]
fn sharing_cycles_and_root_priority() {
    // All directed graphs on three nodes, including self and back edges.
    for mask in 0u32..512 {
        let edges: Vec<Vec<usize>> = (0..3).map(|n| {
            (0..3).filter(|&i| mask & (1 << (3 * n + i)) != 0).collect()
        }).collect();
        fn visit(n: usize, seen: &mut [bool], edges: &[Vec<usize>], out: &mut Vec<usize>) {
            if std::mem::replace(&mut seen[n], true) {
                return;
            }
            for &child in &edges[n] {
                visit(child, seen, edges, out);
            }
            out.push(n);
        }
        let mut expected = Vec::new();
        let mut seen = [false; 3];
        let roots = [2, 0, 2, 1];
        for &root in &roots {
            visit(root, &mut seen, &edges, &mut expected);
        }
        let actual = postorder(3, &roots, |n| edges[n].split_at(edges[n].len() / 2));
        assert_eq!(actual.as_ref(), Some(&expected), "graph {mask}");
    }
}

#[test]
fn empty_incomplete_and_deep() {
    assert_eq!(postorder(0, &[], |_| unreachable!()), Some(Vec::new()));
    assert_eq!(postorder(1, &[1], |_| (&[], &[])), None);
    assert_eq!(postorder(2, &[0], |_| (&[], &[])), None);
    let chain: Vec<usize> = (0..65536).collect();
    let order = postorder(chain.len(), &[chain.len() - 1], |i| (&chain[i.saturating_sub(1)..i], &[]));
    assert_eq!(order, Some(chain));
}
