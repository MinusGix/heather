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

pub(super) fn checked(p: &str, callee: usize, counted: bool) -> String {
    let completion = if counted {
        format!("theorem {p}_pure_guarded(): guarded_program(counted_policy(), {p}_translated(), indirect_blocks(), {}) = True {{ refl }}", callee + 1)
    } else {
        format!("theorem {p}_pure_dag(): word_dag_on({p}_translated(), earlier_rows({p}_pure().len())) = True {{ refl }}")
    };
    format!("
theorem {p}_translation():
    translate_last_first({p}_first_{callee}(), program_counts({p}_first_{callee}())) = Some({p}_pure()) {{ refl }}

theorem {p}_fits(): program_fits({p}_first_{callee}(), program_counts({p}_first_{callee}())) = True {{ refl }}

{completion}
")
}

pub(super) fn returns(p: &str, callee: usize, below: &str, ws: &str, first: &str, rest: &str, source: &str, inputs: &str, guarded: Option<usize>) -> String {
    if let Some(fields) = guarded {
        return format!("    placed_sret_at<M>({p}_fn{callee}(), {below}, {p}_pure(), {p}_inputs(), {p}_fields(),
        {p}_translation(), {p}_fits(), {p}_callees_quiet(), refl, {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(),
        machine, {p}_counts(), {ws}, {first}, {rest}, guard_fuel({rows}),
        λ slot io => guarded_registers(counted_policy(), counted_policy_sound(), {p}_translated(), {callee}, {fields},
            indirect_blocks(), [slot], {ws}, io, {p}_pure_guarded(), refl),
        ⟨refl, ⟨refl, ⟨refl, ⟨refl, refl⟩⟩⟩⟩, λ slot => {source}::agrees_at({inputs}[slot]), λ slot => {source}::agrees_also_at({inputs}[slot]))",
            rows = callee + 1);
    }
    format!("    placed_sret<M>({p}_fn{callee}(), {below}, {p}_pure(), {p}_inputs(), {p}_fields(),
        {p}_translation(), {p}_fits(), {p}_callees_quiet(), refl, {p}_pure_dag(), refl,
        {p}_pure().at_below({callee}, trivial), refl, {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(),
        machine, {p}_counts(), {ws}, refl, {first}, {rest}, ⟨refl, ⟨refl, ⟨refl, ⟨refl, refl⟩⟩⟩⟩,
        λ slot => {source}::agrees_at({inputs}[slot]), λ slot => {source}::agrees_also_at({inputs}[slot]))")
}
