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

// A long loop or a large conditional can consume a declaration's fuel
// even on its own. Split off the first two prefixes and then the two
// arms of the continuation. FitJob::split also checks the join. For a
// shorter spine its children are the original job, so this heuristic
// does not need to recognize any particular program or region.
fn fits(text: &mut String, p: &str, stem: &str, i: usize, size: u64) -> String {
    if size < 96 { return "refl".into(); }
    let check = format!("{p}_checks()");
    let name = format!("{p}_fit_{i}");
    let job = format!("{check}.job({i})");
    text.push_str(&format!("
theorem {name}_header(): {check}.header({stem}_program().drop({i})) = True {{ refl }}
"));
    let mut rest = format!("{name}_part_3()");
    text.push_str(&format!("theorem {rest}: {job}.right().right().right().run().ok = True {{ refl }}\n"));
    for depth in (0..3).rev() {
        let here = format!("{job}{}", ".right()".repeat(depth));
        let part = format!("{name}_part_{depth}()");
        let tail = format!("{name}_rest_{depth}()");
        text.push_str(&format!("theorem {part}: {here}.left().run().ok = True {{ refl }}
theorem {tail}: {here}.run().ok = True {{ {here}.split({part}, {rest}, refl) }}
"));
        rest = tail;
    }
    text.push_str(&format!("theorem {name}(): {check}.slice({i}, 1) = True {{ {check}.single({i}, {rest}, {name}_header()) }}\n"));
    format!("{name}()")
}

pub(super) fn rows(fork: &mut Reading, probe: &str, p: &str, stem: &str, program: &Shape, imports: &str, translated: &str) -> Result<String, String> {
    let m = program.functions;
    let query = format!("{probe}_headers");
    let inline = if program.optimize { "" } else { "import function_ir_inline;\n" };
    fork.define(&query, &format!("{imports}{inline}import {probe};
import bytes_level_translation_staged;
import bytes_level_from_function_ir_mem;
{translated}
fn {p}_headers() → List<Nat> {{
    {stem}_program().map(λ (f: Function) => f.body.size()) ++ translated_headers({p}_translated()) ++ program_writes({stem}_program()).foldr(
        λ (row: List<Bool>) (rest: List<Nat>) => row.map(λ (b: Bool) => match b {{ True => 1, False => 0 }}) ++ rest, [])
}}
"));
    let numbers = fork.read(&format!("{query}::{p}_headers"))?;
    let mut reader = Reader { numbers: &numbers, at: 0 };
    // FitProgram::job indexes the source list, in reverse routine order.
    let sizes = (0..m).map(|_| reader.next()).collect::<Result<Vec<_>, _>>()?;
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
        let head = fits(&mut text, p, stem, i, sizes[i]);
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
    let selected = if program.entries.is_empty() { "(λ _ => False)".to_string() } else { format!("scalar_rows({p}_counts())") };
    let mut tail = format!("check_end({p}_translated(), {selected}, {m})");
    for k in (0..m).rev() {
        text.push_str(&format!("
theorem {p}_valid_{k}(): {p}_row{k}().valid(program_signatures({p}_translated().routines)) = True {{
    {p}_row{k}().indexed_valid_of(program_signatures({p}_translated().routines), refl)
}}
theorem {p}_dag_{k}(): dag_routine({p}_translated().routines, {selected}, {k}, {p}_row{k}()) = True {{ refl }}

theorem {p}_rows_checked_{k}(): CheckedRows({p}_translated(), {selected}, {k}, {p}_translated().routines.drop({k})) {{
    check_row({p}_translated(), {selected}, {k}, {p}_row{k}(), {p}_translated().routines.drop({next}),
        {p}_valid_{k}(), refl, refl, {p}_dag_{k}(), {tail})
}}
", next = k + 1));
        tail = format!("{p}_rows_checked_{k}()");
    }
    Ok(text)
}
