//! A runtime function may name a translated read-only program and prove
//! that it finishes for every well-formed loan. Its executable result must
//! still agree with the source after optimization, independently of the
//! optimizer's relational effects proof.

pub(super) const IMPORTS: &str = "import bytes_level_from_function_ir_read;
import function_ir_eval_rewrites::{EvalRewrites, eval_rewrites_over};
";

pub(super) fn kept(p: &str, stem: &str) -> String {
    format!("
theorem {p}_evaluation(): EvalRewrites({p}_program(), {stem}_program()) {{ refl }}
")
}

pub(super) fn returns(p: &str, stem: &str, source: &str, f: usize, args: &str, answer: &str) -> String {
    format!("    let agrees = eval_rewrites_over({p}_program(), {stem}_program(), {p}_evaluation(), now, {f}, [{args}],
        {answer}, {p}_agrees(now, {args}));
    placed_read_computes<M>({stem}_program(), {p}_translated(), {p}_translation(), {p}_fits(), {stem}_quiet(),
        {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), machine, top, addresses, now, loan,
        {f}, trivial, trivial, [{args}], {answer}, agrees, λ io => {source}::read_complete(now, {args}, io))")
}
