//! Populate or safely replay the shared x86 semantic test prefix in its own
//! resource-bounded process before expensive acceptance suffixes are run.

mod support;

#[path = "support/x86_prefix.rs"]
mod x86_prefix;

#[test]
fn x86_semantic_prefix_is_ready() {
    support::semantic_test_base(x86_prefix::through_isa());
}
