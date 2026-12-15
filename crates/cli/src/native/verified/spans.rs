//! A runtime function may name a translated program and prove
//! that it finishes for every well-formed loan. Its executable result must
//! still agree with the source after optimization, independently of the
//! optimizer's relational effects proof.

pub(super) const READ_IMPORTS: &str = "import bytes_level_from_function_ir_read;
import function_ir_eval_rewrites::{EvalRewrites, eval_rewrites_over};
";

pub(super) fn read_kept(p: &str, stem: &str) -> String {
    format!("
theorem {p}_evaluation(): EvalRewrites({p}_program(), {stem}_program()) {{ refl }}
")
}

pub(super) fn read_returns(p: &str, stem: &str, source: &str, f: usize, args: &str, answer: &str) -> String {
    format!("    let agrees = eval_rewrites_over({p}_program(), {stem}_program(), {p}_evaluation(), now, {f}, [{args}],
        {answer}, {p}_agrees(now, {args}));
    placed_read_computes<M>({stem}_program(), {p}_translated(), {p}_translation(), {p}_fits(), {stem}_quiet(),
        {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), machine, top, addresses, now, loan,
        {f}, trivial, trivial, [{args}], {answer}, agrees, λ io => {source}complete(now, {args}, io))")
}

pub(super) const WRITE_IMPORTS: &str = "import bytes_level_from_function_ir_write;
";

// The source supplies a decidable comparison of the two executable
// writers. Its proof must cover the actual arguments and buffer file.
pub(super) fn write_kept(p: &str, stem: &str, hooks: &str) -> String {
    format!("
theorem {p}_evaluation(): {hooks}shape({p}_program(), {stem}_program()) {{ refl }}
")
}

pub(super) fn write_returns(p: &str, stem: &str, hooks: &str, f: usize, args: &str, answer: &str) -> String {
    format!("    let same = {hooks}rewrites({p}_program(), {stem}_program(), Cons(span, rest), [{args}], {p}_evaluation());
    let agrees = trans(sym(same), {p}_runs(span, rest, {args}));
    placed_write_computes<M>({stem}_program(), {p}_translated(), {p}_translation(), {p}_fits(),
        {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), machine, top, addresses, Cons(span, rest), {p}_marks(), loan,
        {f}, trivial, trivial, [{args}], {answer}.value, Cons({answer}.after, rest), agrees,
        λ io => {hooks}complete(Cons(span, rest), {args}, io))")
}
