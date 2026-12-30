//! Smoke-test that the pure-Rust microbenchmarks and standalone scale cases
//! run cleanly without panicking or failing at their smallest size.
#![forbid(unsafe_code)]

use heather_k1_bench::{micro, scale};

#[test]
fn micro_suite_runs_and_passes_smoke() {
    heather_k1::nesting::deep(|| {
        // 50 ms per size is plenty for every microbenchmark at its smallest sizes.
        let results = micro::run_all("", 50_000_000);
        assert!(!results.is_empty());
        for series in &results {
            assert!(
                series.points.len() >= 2,
                "{} produced too few points: {:?} (stopped: {:?})",
                series.name,
                series.points.len(),
                series.stopped
            );
            if series.name == "micro/k1-omega shared DAG" {
                assert!(
                    series.stopped.is_none(),
                    "{} regressed into a cliff: {:?}",
                    series.name,
                    series.stopped
                );
            } else if let Some((n, why)) = &series.stopped {
                assert_eq!(
                    why, "Fuel",
                    "{} failed unexpectedly at n={n}: {why}",
                    series.name
                );
            }
        }
    });
}

#[test]
fn standalone_scale_cases_run_at_smallest_size() {
    heather_k1::nesting::deep(|| {
        heather_trace::start();
        let cache = std::env::temp_dir().join(format!("k1-bench-smoke-{}", std::process::id()));
        for case in scale::SCALE_CASES.iter().filter(|c| c.imports.is_empty()) {
            let results = scale::run_cases(case.name, 5_000_000, &cache)
                .unwrap_or_else(|e| panic!("{}: {e}", case.name));
            assert_eq!(results.len(), 1);
            let s = &results[0];
            assert!(
                !s.points.is_empty(),
                "{} failed at smallest size: {:?}",
                s.name,
                s.stopped
            );
            assert!(
                s.stopped.is_none(),
                "{} returned error: {:?}",
                s.name,
                s.stopped
            );
        }
        let _ = std::fs::remove_dir_all(&cache);
    });
}
