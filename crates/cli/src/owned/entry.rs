//! Proofs about a public System V entry and its optional source equality.
//! Both statements use exactly the frame, widths and bytes published by
//! the assembler. The kernel checks the encoders and proof at the declared
//! source signature. Rust never needs to recognize a particular data type.

use super::image::{SysvFrame, SysvPrefix};

const MACHINE: &str = "fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<u8>, origin: u64,
    stack: Stack<M>(fetch, data), top: Nat, spans: Spans, blocks: Blocks";
const ACTUAL: &str = "fetch, data, last, origin, stack, top, spans, blocks";

/// The reflection proof and the source proof have the same machine premises.
/// Indirect results also require a proof of the shape of the source output.
struct Public {
    reflected: (&'static str, &'static str),
    pinned: (&'static str, &'static str),
    layout: String,
    evidence: String,
    result_check: &'static str,
}

impl Public {
    fn new(text: &mut String, p: &str, prefix: &SysvPrefix<'_>) -> Self {
        let ns = prefix.registers.iter().map(|(i, w)| format!("SysvNarrow({i}, {w})")).collect::<Vec<_>>().join(", ");
        let widths = prefix.widths.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
        let code = prefix.bytes.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ");
        let scratch = prefix.arrays.0.iter().map(|(elem, n)| format!("Scratch({elem}, {n})")).collect::<Vec<_>>().join(", ");
        let views = prefix.results.contains(&true);
        let output = |results: usize| if views {
            let mask = prefix.results.iter().map(|&r| if r { "True" } else { "False" }).collect::<Vec<_>>().join(", ");
            format!("[{mask}]")
        } else { results.to_string() };
        // Use the very return slots in the selected entry contract.
        // Floor-setting adapters use budget - 8 for the private return
        // address even in the acyclic scratch + indirect case.
        let bound = prefix.stack;
        let room = if prefix.placed_rooms().is_some() { format!("{p}_entry_rooms(0)") }
            else { format!("routine_rooms({p}_q().routines, 0)") };
        let i = if bound.guarded || matches!(bound.frame, SysvFrame::ArrayWide { .. }) {
            format!("({p}_budget() - 8)")
        } else { room.clone() };
        let count = prefix.widths.len();
        let public = match bound.frame {
            SysvFrame::Direct => i.clone(),
            SysvFrame::Triple => format!("{i} + 16"),
            SysvFrame::Stacked => format!("many_entry({i}, {count})"),
            SysvFrame::Guarded { .. } => format!("guard_slot({p}_budget(), {count})"),
            SysvFrame::Wide { budget: None, .. } => format!("wide_base({count}, {i}) + 16"),
            SysvFrame::Wide { budget: Some(_), .. } => format!("wide_base({count}, {i} + 16) + 16"),
            SysvFrame::Arrays { .. } => format!("{i} + 8 + array_reserve([{scratch}])"),
            SysvFrame::ArrayStack { args, budget: None } => format!("{i} + 8 + array_stack_size({args}, [{scratch}])"),
            SysvFrame::ArrayStack { args, budget: Some(_) } | SysvFrame::ArrayWide { args, .. } =>
                format!("guard_array_slot({i}, {args}, [{scratch}])"),
        };
        text.push_str(&format!("
theorem {p}_sysv_stack(): PublicStack(SysvStack({}, {}, {}),
    {room}, {i}, {public}) {{
    PublicStack(refl, trivial, refl, refl)
}}
", bound.shim, bound.entry, bound.total));
        let stack = if prefix.widths.is_empty() || prefix.stack.frame == SysvFrame::Direct { String::new() }
            else { format!(" ++ owned_sysv::narrow_stack([{widths}], 6)") };
        text.push_str(&format!("
theorem {p}_sysv_signature(): owned_sysv::narrow_params({p}_ds(), {p}_fs()) = Some([{ns}]{stack}) {{ refl }}
"));
        let (reflected, pinned, layout, checks, result_check) = match prefix.stack.frame {
            SysvFrame::Direct => {
                text.push_str(&format!("
theorem {p}_sysv_adapter<M>(): SysvAdapter<M>([{ns}], [{code}]) {{
    sysv_adapter<M>([{ns}], [{code}], refl, refl)
}}
"));
                (("SysvEntry", "sysv_entry"), ("PinnedSysvEntry", "pinned_sysv_entry"),
                    format!("[{ns}], [{code}]"), format!("{p}_sysv_adapter<M>(), {p}_acyclic(), refl"), "")
            }
            SysvFrame::Guarded { budget } => (("SysvGuardEntry", "sysv_guard_entry"), ("PinnedGuardEntry", "pinned_guard_entry"),
                format!("[{ns}], [{widths}], {budget}, [{code}]"), "refl, refl, refl".into(), ""),
            SysvFrame::Arrays { args } | SysvFrame::ArrayStack { args, .. } => {
                match prefix.stack.frame {
                    SysvFrame::ArrayStack { budget: Some(n), .. } =>
                        (("SysvGuardArrayEntry", "sysv_guard_array_entry"), ("PinnedGuardArrayEntry", "pinned_guard_array_entry"),
                            format!("[{ns}], [{widths}], {args}, [{scratch}], {n}, [{code}]"), "refl, refl, refl".into(), ""),
                    SysvFrame::ArrayStack { budget: None, .. } =>
                        (("SysvArrayStackEntry", "sysv_array_stack_entry"), ("PinnedArrayStackEntry", "pinned_array_stack_entry"),
                            format!("[{ns}], [{widths}], {args}, [{scratch}], [{code}]"), format!("{p}_acyclic(), refl, refl, refl"), ""),
                    _ => (("SysvArraysEntry", "sysv_arrays_entry"), ("PinnedArraysEntry", "pinned_arrays_entry"),
                        format!("[{ns}], {args}, [{scratch}], [{code}]"), format!("{p}_acyclic(), refl, refl, refl"), ""),
                }
            }
            SysvFrame::Stacked => (("SysvManyEntry", "sysv_many_entry"), ("PinnedManyEntry", "pinned_many_entry"),
                format!("[{ns}], [{widths}], [{code}]"), format!("{p}_acyclic(), refl, refl, refl"), ""),
            SysvFrame::Triple => (("SysvSretEntry", "sysv_sret_entry"), ("PinnedTripleEntry", "pinned_triple_entry"),
                format!("[{code}]"), format!("{p}_acyclic(), refl, refl"), ", refl"),
            // Views share the scatter with scalar returns. The contract
            // records the positions of addresses in the returned words.
            SysvFrame::ArrayWide { args, results, budget } => {
                let signatures = if views {
                    (("SysvArrayViewEntry", "sysv_array_view_entry"), ("PinnedArrayViewEntry", "pinned_array_view_entry"))
                } else {
                    (("SysvArrayWideEntry", "sysv_array_wide_entry"), ("PinnedArrayWideEntry", "pinned_array_wide_entry"))
                };
                let out = output(results);
                (signatures.0, signatures.1, format!("[{ns}], [{widths}], {args}, [{scratch}], {out}, {budget}, [{code}]"),
                    "refl, refl, refl".into(), ", refl")
            }
            SysvFrame::Wide { args, results, budget } => {
                let signatures = match (budget.is_some(), views) {
                    (false, false) => (("SysvWideEntry", "sysv_wide_entry"), ("PinnedWideEntry", "pinned_wide_entry")),
                    (false, true) => (("SysvViewEntry", "sysv_view_entry"), ("PinnedViewEntry", "pinned_view_entry")),
                    (true, false) => (("SysvGuardWideEntry", "sysv_guard_wide_entry"), ("PinnedGuardWideEntry", "pinned_guard_wide_entry")),
                    (true, true) => (("SysvGuardViewEntry", "sysv_guard_view_entry"), ("PinnedGuardViewEntry", "pinned_guard_view_entry")),
                };
                let out = output(results);
                let (guard, checks) = match budget {
                    Some(n) => (format!("{n}, "), "refl, refl, refl".into()),
                    None => (String::new(), format!("{p}_acyclic(), refl, refl, refl")),
                };
                (signatures.0, signatures.1, format!("{args}, {out}, [{ns}], [{widths}], {guard}[{code}]"), checks, ", refl")
            }
        };
        Self { reflected, pinned, layout, evidence: checks, result_check }
    }
}

pub(super) fn emit(text: &mut String, p: &str, adapter: Option<&SysvPrefix<'_>>, pin: Option<(&str, bool)>, rooms: &str) {
    let site = format!("{p}_q(), Site<M>(fetch, data, {p}_started().program, last, origin), stack, top, spans, blocks");
    let public = adapter.map(|prefix| Public::new(text, p, prefix));
    if let Some(Public { reflected: (claim, proof), layout, evidence, .. }) = &public {
        text.push_str(&format!("
theorem {p}_sysv_entry<M>({MACHINE}):
    {claim}<M>({site}, {layout}{rooms})
{{
    {proof}<M>({site}, {layout},
        {p}_tracks<M>({ACTUAL}), {evidence}{rooms})
}}
"));
    }

    let Some((f, pres)) = pin else { return };
    if pres {
        text.push_str(&format!("
// This precondition is specific to the source encoder's domain.
theorem {p}_source_pres(a: {f}::PinInput):
    spec_pres(spec_tys({p}_ds()), spec_strs({p}_ds()), funcs_at({p}_pf()), spec_dflt({p}_ds()), spec_quiet({p}_pf()), 0, {f}::pin_args(a)) {{
    {f}::pin_pres(a)
}}
"));
    }
    let at = format!("spec_tys({p}_ds()), spec_prog(spec_tys({p}_ds()), spec_strs({p}_ds()), {p}_pf(), spec_dflt({p}_ds()), spec_quiet({p}_pf())),
        {site}, {f}::pin_args(a), {f}::pin_result(a)");
    text.push_str(&format!("
// Source equality at the declared encoders, including any caller write-back.
theorem {p}_source_entry<M>(a: {f}::PinInput,
    {MACHINE}):
    PinnedEntry<M>({at}{rooms}) {{
    pinned_entry<M>({at},
        {p}_end_to_end<M>({ACTUAL}), {f}::pin(a){rooms})
}}
"));
    if let Some(Public { pinned: (claim, proof), layout, evidence, result_check, .. }) = public {
        text.push_str(&format!("
theorem {p}_source_sysv_entry<M>(a: {f}::PinInput,
    {MACHINE}):
    {claim}<M>({at}, {layout}{rooms}) {{
    {proof}<M>({at}, {layout},
        {p}_source_entry<M>(a, {ACTUAL}), {evidence}{result_check}{rooms})
}}
"));
    }
}
