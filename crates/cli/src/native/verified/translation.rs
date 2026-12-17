//! Large span programs need named translation, permission and call checks.
//! The same program and count table occur in all three proofs. The reader
//! evaluates the ordinary translation; only the certificate splits it up.

use super::{Reading, Shape};
use crate::native::lowered::Reader;

pub(super) const IMPORTS: &str = "import bytes_level_translation_staged;
import bytes_level_unlent;
import bytes_level_from_function_ir_staged;
import bytes_level_indexed_valid;
";

// Estimate the cost of each left side down the Compose/Conditional
// spine. Leave the final subtree as a single reduction. The split
// points affect kernel work only, never the expression being proved.
fn batches(sizes: &[u64]) -> Vec<usize> {
    let Some((_, left)) = sizes.split_last() else { return vec![] };
    if sizes.iter().fold(0_u64, |n, x| n.saturating_add(*x)) < 96 { return vec![]; }
    let mut out = Vec::new();
    let mut cost = 0;
    let mut start = 0;
    for (i, &size) in left.iter().enumerate() {
        let n = size.clamp(1, 48);
        // Keep individual joins small even with many empty regions.
        if i != start && (cost + n > 48 || i - start == 24) {
            out.push(i - start);
            start = i;
            cost = 0;
        }
        cost += n;
    }
    if start != left.len() { out.push(left.len() - start); }
    out
}

fn fits(text: &mut String, p: &str, stem: &str, i: usize, sizes: &[u64]) -> String {
    let batches = batches(sizes);
    if batches.is_empty() { return "refl".into(); }
    let check = format!("{p}_checks()");
    let name = format!("{p}_fit_{i}");
    let job = format!("{check}.job({i})");
    let mut at: usize = batches.iter().sum();
    let mut rest = format!("{name}_rest_{at}()");
    text.push_str(&format!("
theorem {name}_header(): {check}.header({stem}_program().drop({i})) = True {{ refl }}
theorem {rest}: fit_after({at}, {job}).run().ok = True {{ refl }}
"));
    for len in batches.into_iter().rev() {
        at -= len;
        let here = if at == 0 { job.clone() } else { format!("fit_after({at}, {job})") };
        let tail = format!("{name}_rest_{at}()");
        text.push_str(&format!("theorem {tail}: {here}.run().ok = True {{ fit_join({len}, {here}, refl, {rest}) }}\n"));
        rest = tail;
    }
    text.push_str(&format!("theorem {name}(): {check}.slice({i}, 1) = True {{ {check}.single({i}, {rest}, {name}_header()) }}\n"));
    format!("{name}()")
}

pub(super) fn rows(fork: &mut Reading, probe: &str, p: &str, stem: &str, program: &Shape, labels: super::spans::Labels, imports: &str, translated: &str) -> Result<String, String> {
    let m = program.functions;
    let query = format!("{probe}_headers");
    let inline = if program.optimize { "" } else { "import function_ir_inline;\n" };
    fork.define(&query, &format!("{imports}{inline}import {probe};
import bytes_level_translation_staged;
import bytes_level_from_function_ir_mem;
{translated}
fn {p}_spine(r: StructuredRegion) → List<Nat> {{
    match r {{
        Compose(a, b) => Cons(a.size(), {p}_spine(b)),
        Conditional(_, _, _, _, a, b) => Cons(a.size() + 1, {p}_spine(b)),
        _ => [r.size()],
    }}
}}
fn {p}_headers() → List<Nat> {{
    {stem}_program().foldr(λ (f: Function) (rest: List<Nat>) => {{
        let sizes = {p}_spine(f.body);
        Cons(sizes.len(), sizes ++ rest)
    }}, []) ++ translated_headers({p}_translated()) ++ program_writes({stem}_program()).foldr(
        λ (row: List<Bool>) (rest: List<Nat>) => row.map(λ (b: Bool) => match b {{ True => 1, False => 0 }}) ++ rest, [])
}}
"));
    let numbers = fork.read(&format!("{query}::{p}_headers"))?;
    let mut reader = Reader { numbers: &numbers, at: 0 };
    // FitProgram::job indexes the source list, in reverse routine order.
    let mut sizes = Vec::with_capacity(m);
    for _ in 0..m {
        let count = reader.next()?;
        if count == 0 || count > numbers.len() as u64 { return Err("malformed fit partition".into()); }
        sizes.push((0..count).map(|_| reader.next()).collect::<Result<Vec<_>, _>>()?);
    }
    let mut all = Vec::with_capacity(m);
    let mut text = String::new();
    let mut earlier = "[]".to_string();
    let mut previous = "[]".to_string();
    let mut step = "refl".to_string();
    for k in 0..m {
        let row = format!("{p}_row{k}()");
        let rs = format!("{p}_rows{k}()");
        all.push(row.clone());
        let params = reader.typed_ids()?;
        let results = reader.typed_ids()?;
        let first = format!("{stem}_first_{k}()");
        let ok = format!("{p}_translated{k}()");
        text.push_str(&format!("
fn {row} → Routine {{ translated_header({stem}_fn{k}(), {k}, {p}_counts(), {params}, {results}) }}
fn {rs} → List<Routine> {{ {previous} ++ [{row}] }}
theorem {ok}: TranslatedRows({first}, {p}_counts(), {rs}) {{
    translate_next({stem}_fn{k}(), {earlier}, {p}_counts(), {previous}, {row}, {step}, refl)
}}
"));
        earlier = first;
        previous = rs;
        step = ok;
    }
    text.push_str(&format!("
fn {p}_translated() → Program {{ Program([{}]) }}
", all.join(", ")));
    // A permission on the source is an upper bound. A pruned routine
    // can write fewer buffers. The fit checker needs exactly the writes
    // of the chosen program, and verifies them with FitProgram::more.
    let mut rows = Vec::new();
    for &n in program.lent.as_ref().unwrap() {
        let mut row = Vec::new();
        for _ in 0..n {
            row.push(match reader.next()? {
                0 => "False",
                1 => "True",
                _ => return Err("malformed translated permission".into()),
            });
        }
        rows.push(format!("[{}]", row.join(", ")));
    }
    if reader.at != numbers.len() { return Err("unexpected data after translated permissions".into()); }
    let permissions = format!("[{}]", rows.join(", "));
    text.push_str(&format!("
fn {p}_checks() → FitProgram {{ FitProgram({stem}_program(), {p}_counts(), {permissions}) }}

theorem {p}_tables_{m}(): {p}_checks().built({m}) {{ refl }}
theorem {p}_fits_{m}(): {p}_checks().rest({m}) = True {{ refl }}
"));
    for i in (0..m).rev() {
        let next = i + 1;
        if next % 4 == m % 4 {
            let at = next.saturating_sub(4);
            let len = next - at;
            text.push_str(&format!("
theorem {p}_tables_{at}(): {p}_checks().built({at}) {{
    {p}_checks().more({at}, {len}, refl, {p}_tables_{next}())
}}
"));
        }
        let head = fits(&mut text, p, stem, i, &sizes[i]);
        text.push_str(&format!("
theorem {p}_fits_{i}(): {p}_checks().rest({i}) = True {{
    {p}_checks().prepend({i}, 1, {head}, {p}_fits_{next}())
}}
"));
    }
    text.push_str(&format!("
theorem {p}_counts_ok(): program_counts({stem}_program()) = {p}_counts() {{
    {p}_checks().checked_counts({p}_tables_0(), refl)
}}

theorem {p}_translation(): translate_program({stem}_program()) = Some({p}_translated()) {{
    translate_rows({stem}_program(), {p}_counts(), {previous}, {p}_counts_ok(), {step})
}}

theorem {p}_fits(): program_fits({stem}_program(), program_counts({stem}_program())) = True {{
    {p}_checks().finish({p}_tables_0(), refl, {p}_fits_0())
}}
"));
    let selected = if labels != super::spans::Labels::Dag { "(λ _ => False)".to_string() } else { format!("scalar_rows({p}_counts())") };
    text.push_str(&checked_rows(p, &format!("{p}_translated()"), &selected, m, |k| format!("{p}_row{k}()")));
    Ok(text)
}

// Check the signatures, allocation and call order of the actual program
// being lowered. Only the translation also needs the public DAG selection.
pub(super) fn checked_rows(p: &str, program: &str, selected: &str, m: usize, row: impl Fn(usize) -> String) -> String {
    let mut text = String::new();
    let mut tail = format!("check_end({program}, {selected}, {m})");
    for k in (0..m).rev() {
        let row = row(k);
        text.push_str(&format!("
theorem {p}_valid_{k}(): {row}.valid(program_signatures({program}.routines)) = True {{
    {row}.indexed_valid_of(program_signatures({program}.routines), refl)
}}
theorem {p}_dag_{k}(): dag_routine({program}.routines, {selected}, {k}, {row}) = True {{ refl }}

theorem {p}_rows_checked_{k}(): CheckedRows({program}, {selected}, {k}, {program}.routines.drop({k})) {{
    check_row({program}, {selected}, {k}, {row}, {program}.routines.drop({next}),
        {p}_valid_{k}(), refl, refl, {p}_dag_{k}(), {tail})
}}
", next = k + 1));
        tail = format!("{p}_rows_checked_{k}()");
    }
    text
}

#[cfg(test)]
mod tests {
    use super::batches;

    #[test]
    fn fit_batches_follow_the_whole_continuation() {
        assert!(batches(&[7, 8, 9]).is_empty());
        assert!(batches(&[160]).is_empty());
        assert_eq!(batches(&[1, 2, 93, 97]), [2, 1]);
        let mut sizes = vec![1; 19];
        for _ in 0..8 { sizes.extend([32, 1]); }
        assert_eq!(batches(&sizes).iter().sum::<usize>(), sizes.len() - 1);
        let mut empty = vec![0; 100];
        empty.push(128);
        assert_eq!(batches(&empty), [24, 24, 24, 24, 4]);
    }
}
