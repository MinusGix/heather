//! v0.1 dogfooding tests: exercise the public `std` library strictly through
//! top-level facades (`std::std`, `std::core`, `std::order`, `std::text`,
//! `std::word`, `std::num`, `std::analysis`, `std::float`, `std::linear`,
//! `std::graph`) so missing re-exports, silent glob drops, and broken
//! ergonomics are caught immediately.
mod programs;
use programs::check;

const CORE_DATA: &str = include_str!("dogfood_core_data.hthr");
const LINEAR_FLOAT: &str = include_str!("dogfood_linear_float.hthr");

#[test]
fn dogfood_core_order_data_text_word() {
    let (ok, text) = check("dogfood-core-data", &[CORE_DATA.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn dogfood_num_analysis_float_linear_graph() {
    let (ok, text) = check("dogfood-linear-float", &[LINEAR_FLOAT.to_owned()]).remove(0);
    assert!(ok, "{text}");
}
