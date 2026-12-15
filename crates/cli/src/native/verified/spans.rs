//! A span export proves completion on its translated program for every
//! well-formed loan. The optimizer preserves relational effects. Checking
//! initialization of the retained program turns that into equality of the
//! executable result, including the entire buffer file.

use super::{Reading, Shape};

pub(super) const IMPORTS: &str = "import bytes_level_from_function_ir_read;
import bytes_level_from_function_ir_write;
import function_ir_initialized;
import function_ir_determinate_program;
";

pub(super) const GUARD_IMPORTS: &str = "import bytes_memory::{Blocks};
import bytes_level_guarded_program;
import bytes_level_guarded_counted;
import bytes_level_guarded_complete;
";

fn blocks(p: &str, write: bool) -> String {
    if write { format!("Blocks(λ b => function_ir_writes::marked({p}_marks(), b))") }
    else { "Blocks(λ _ => False)".to_string() }
}

/// A scalar entry beside a reader can complete by the DAG lemma or
/// use the same counted loop proofs as the reader itself.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Labels { None, Dag, Guarded }

pub(super) fn select(fork: &mut Reading, probe: &str, p: &str, stem: &str, program: &Shape) -> Result<Option<Labels>, String> {
    let query = format!("{probe}_completion");
    let blocks = blocks(p, program.marks.is_some());
    let flag = |b| if b { "True" } else { "False" };
    fork.define(&query, &format!("import {probe};
import bytes_level_shared_candidate;
import bytes_level_from_function_ir;
import bytes_level_unlent;
import bytes_level::{{Program}};
import option;
import bytes_memory::{{Blocks}};
import function_ir_writes;
import bool;
import list;
import nat;
fn {p}_guarded() → List<Nat> {{
    match guarded_candidate({stem}_program(), {entry}, {blocks}, False, {optimized}) {{
        False => [0],
        True => match {labels} {{
            False => [1],
            True => match translate_program({stem}_program()) {{
                None => [0],
                Some(translated) => match unlent_dag(translated, {p}_counts()) {{ True => [2], False => [3] }},
            }},
        }},
    }}
}}
", entry = program.root, labels = flag(!program.entries.is_empty()), optimized = flag(program.optimize)));
    match fork.read(&format!("{query}::{p}_guarded"))?.as_slice() {
        [1] => Ok(Some(Labels::None)),
        [2] => Ok(Some(Labels::Dag)),
        [3] => Ok(Some(Labels::Guarded)),
        [0] => Ok(None),
        _ => Err("malformed span completion answer".into()),
    }
}

// Each routine can call only previously checked rows. Use the entry's
// write permissions throughout the proof, including inside callees.
pub(super) fn guards(p: &str, program: &Shape) -> String {
    let mut text = format!("\nfn {p}_blocks() → Blocks {{ {} }}\n", blocks(p, program.marks.is_some()));
    let mut prefix = "refl".to_string();
    for k in 0..=program.root {
        let n = k + 1;
        text.push_str(&format!("
theorem {p}_guard_{k}(): guarded_routine(counted_policy(), {p}_translated(), {p}_blocks(), {k}) = True {{ refl }}
theorem {p}_guarded_{n}(): guarded_program(counted_policy(), {p}_translated(), {p}_blocks(), {n}) = True {{
    guarded_more(counted_policy(), {p}_translated(), {p}_blocks(), {k}, {prefix}, {p}_guard_{k}())
}}
"));
        prefix = format!("{p}_guarded_{n}()");
    }
    text
}

pub(super) fn initialized(p: &str, stem: &str, m: usize) -> String {
    if p == stem { return String::new(); }
    let mut text = String::new();
    let mut prior = "[]".to_string();
    let mut proof = "refl".to_string();
    for k in 0..m {
        text.push_str(&format!("
theorem {p}_init_{k}(): program_initialized({stem}_first_{k}()) = True {{
    initialized_cons({stem}_fn{k}(), {prior}, refl, {proof})
}}
"));
        prior = format!("{stem}_first_{k}()");
        proof = format!("{p}_init_{k}()");
    }
    format!("{text}
theorem {p}_initialized(): program_initialized({stem}_program()) = True {{ {proof} }}
")
}

// The same argument applies to an unlent label in a reading program,
// where the buffer file is empty.
pub(super) fn read_agreement(p: &str, stem: &str, f: usize, now: &str, args: &str, answer: &str, source: String) -> String {
    if p == stem { return source; }
    format!("rewritten_read({p}_program(), {stem}_program(), {f}, {p}_cut_keeps({f}, refl),
        {p}_initialized(), {p}_evaluable(), {p}_defined_everywhere(), {p}_quiet(), {stem}_quiet(),
        {now}, [{args}], trivial, {answer}, {source})")
}

pub(super) fn read_returns(p: &str, stem: &str, f: usize, n: u64, args: &str, answer: &str) -> String {
    let agrees = read_agreement(p, stem, f, "now", args, answer, format!("{p}_agrees(now, {args})"));
    let complete = format!("guarded_read(counted_policy(), counted_policy_sound(),
            {p}_translated(), {f}, {n}, now, [{args}], io, {p}_guarded_{rows}(), refl)", rows = f + 1);
    format!("    let agrees = {agrees};
    placed_read_counts<M>({stem}_program(), {p}_translated(), {p}_translation(), {p}_fits(), {stem}_quiet(),
        {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), machine, top, addresses, now,
        {p}_counts(), {p}_counts_ok(), loan, {f}, {n}, refl, trivial, trivial, [{args}], {answer}, agrees, λ io => {complete})")
}

pub(super) fn write_returns(p: &str, stem: &str, f: usize, n: u64, args: &str, answer: &str) -> String {
    let result = format!("{p}_runs(span, rest, {args})");
    let agrees = if p == stem { result } else {
        format!("rewritten_file({p}_program(), {stem}_program(), {f}, {p}_cut_keeps({f}, refl),
        {p}_initialized(), {p}_evaluable(), {p}_defined_everywhere(), Cons(span, rest), [{args}], trivial,
        Ending(word := {answer}.value, buffers := Cons({answer}.after, rest)), {result})")
    };
    let complete = format!("guarded_write(counted_policy(), counted_policy_sound(),
            {p}_translated(), {f}, {n}, {p}_marks(), Cons(span, rest), [{args}], io, {p}_guarded_{rows}(), refl)", rows = f + 1);
    format!("    let agrees = {agrees};
    placed_write_counts<M>({stem}_program(), {p}_translated(), {p}_translation(), {p}_fits(),
        {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), machine, top, addresses, Cons(span, rest), {p}_marks(),
        {p}_counts(), {p}_counts_ok(), loan, {f}, {n}, refl, trivial, trivial, [{args}], {answer}.value,
        Cons({answer}.after, rest), agrees, λ io => {complete})")
}
