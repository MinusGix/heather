//! An indirect System V result uses an address without a length word.
//! Translate the callee table, then add one routine to store the fields.
//! The kernel checks the call arguments, every field and the saved address.

pub(super) fn translated(p: &str, callee: usize, arity: usize, fields: usize) -> String {
    // Reserve fresh address temporaries for every field.
    let inputs = fields * 8;
    format!("
fn {p}_pure() → List<Routine> {{
    translate_last_first({p}_first_{callee}(), program_counts({p}_first_{callee}())).unwrap_or([])
}}
fn {p}_inputs() → List<Typed> {{ words_typed(List::count_from({inputs}, {arity})) }}
fn {p}_fields() → List<Nat> {{ List::count_from({start}, {fields}) }}
fn {p}_translated() → Program {{
    indirect_program({p}_pure(), indirect_export({callee}, {p}_inputs(), {p}_fields()))
}}
", start = inputs + arity)
}

pub(super) fn checked(p: &str, callee: usize) -> String {
    format!("
theorem {p}_translation():
    translate_last_first({p}_first_{callee}(), program_counts({p}_first_{callee}())) = Some({p}_pure()) {{ refl }}

theorem {p}_fits(): program_fits({p}_first_{callee}(), program_counts({p}_first_{callee}())) = True {{ refl }}

theorem {p}_pure_dag(): word_dag_on({p}_translated(), earlier_rows({p}_pure().len())) = True {{ refl }}
")
}

pub(super) fn returns(p: &str, callee: usize, below: &str, ws: &str, first: &str, rest: &str, source: &str, inputs: &str) -> String {
    format!("    placed_sret<M>({p}_fn{callee}(), {below}, {p}_pure(), {p}_inputs(), {p}_fields(),
        {p}_translation(), {p}_fits(), {p}_callees_quiet(), refl, {p}_pure_dag(), refl,
        {p}_pure().at_below({callee}, trivial), refl, {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(),
        machine, {p}_counts(), {ws}, refl, {first}, {rest}, ⟨refl, ⟨refl, ⟨refl, ⟨refl, refl⟩⟩⟩⟩,
        λ slot => {source}::agrees_at({inputs}[slot]), λ slot => {source}::agrees_also_at({inputs}[slot]))")
}
