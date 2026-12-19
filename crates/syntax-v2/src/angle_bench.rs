use super::parse_with;
use std::fmt::Write;
use std::time::Instant;

fn measure<const C: bool>(input: &str, roots: usize, errors: usize) -> f64 {
    let start = Instant::now();
    let ast = parse_with::<C>(std::hint::black_box(input));
    let ms = start.elapsed().as_secs_f64() * 1000.;
    assert_eq!((ast.roots.len(), ast.errors.len()), (roots, errors));
    std::hint::black_box(ast);
    ms
}

fn compare(label: &str, b: &str, c: &str, roots: usize, errors: usize) {
    let mut bs = Vec::new();
    let mut cs = Vec::new();
    for i in 0..12 {
        if i % 2 == 0 {
            bs.push(measure::<false>(b, roots, errors));
            cs.push(measure::<true>(c, roots, errors));
        } else {
            cs.push(measure::<true>(c, roots, errors));
            bs.push(measure::<false>(b, roots, errors));
        }
    }
    print!("{label}");
    for (src, times) in [(b, &mut bs), (c, &mut cs)] {
        let samples = &mut times[2..];
        samples.sort_by(f64::total_cmp);
        let ms = (samples[4] + samples[5]) / 2.;
        print!(" | {ms:.3} ms {:.3} MB/s", src.len() as f64 / (1000. * ms));
    }
    println!();
}

#[test]
#[ignore = "run in release with --ignored --nocapture"]
fn angle_cost() {
    for n in [10_000, 50_000] {
        let (mut b, mut c) = (String::new(), String::new());
        for i in 0..n {
            writeln!(
                b,
                "fn d{i}(xs: List(Option(Nat)), m: Map(K, V), x: A) -> A {{ f::<A>(x) }}"
            )
            .unwrap();
            writeln!(
                c,
                "fn d{i}(xs: List<Option<Nat>>, m: Map<K, V>, x: A) -> A {{ f<A>(x) }}"
            )
            .unwrap();
        }
        compare(&format!("decls {n}"), &b, &c, n, 0);
        for (label, src, errors) in [
            (
                "spaced",
                format!("axiom t: {}z;", "a < b && c < d && ".repeat(n)),
                0,
            ),
            (
                "compact",
                format!("axiom t: {}z;", "a<b&&c<d&&".repeat(n)),
                0,
            ),
            (
                "nested",
                format!("axiom t: {}z{};", "a < (".repeat(n), ")".repeat(n)),
                0,
            ),
            (
                "unclosed",
                format!("axiom t: {}; axiom ok: T;", "a<".repeat(n)),
                1,
            ),
        ] {
            compare(&format!("{label} {n}"), &src, &src, 1, errors);
        }
    }
}
