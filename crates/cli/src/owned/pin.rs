//! Compose a source equality with the actual placed program, optimizer
//! replay and public entry in an owned certificate. An exported `f::pin`
//! opts in. Its presence and the decoded ABI only select a statement.
//! The kernel checks that statement, including the call to the source and
//! the write-back values, before any artifact is published.

use super::{Layout, Mode, Param, image};
use image::SeqElem;

// The slots of a source proof, in the order the generated theorem binds
// them. No input is recovered from the generated assembly.
pub(super) struct Pin {
    formals: &'static str,
    args: &'static str,
    inputs: String,
    outputs: String,
    triple: Option<String>,
    function: String,
}

pub(super) fn select(f: &str, params: &[Param], results: &[Layout]) -> Result<Pin, String> {
    use Layout::{Record, Seq, Word};
    let layouts: Vec<_> = params.iter().map(|p| &p.layout).collect();
    let mut triple = None;
    let (formals, args, inputs, outputs) = match (layouts.as_slice(), results) {
        ([Seq(SeqElem::Word(8)), Word(8), Word(8)], [Word(8)]) if params[0].mode != Mode::Write => (
            "xs: List<u64>, i, d: u64, fits: xs.len() < Nat::pow(2, 64)", "xs, i, d, fits",
            "owned_pin::read_args(xs, i, d)".into(), format!("[owned_pin::read_word({f}(xs, i, d))]")),
        ([Seq(SeqElem::Word(8)), Word(8), Word(8)], []) if params[0].mode == Mode::Write => (
            "xs: List<u64>, i, v: u64, fits: xs.len() < Nat::pow(2, 64)", "xs, i, v, fits",
            "owned_pin::read_args(xs, i, v)".into(), format!("[owned_pin::write_result({f}(xs, i, v).after)]")),
        ([Seq(SeqElem::Word(8)), Word(8), Word(8)], [Word(8)]) => (
            "xs: List<u64>, c, v: u64, fits: xs.len() < Nat::pow(2, 64)", "xs, c, v, fits",
            format!("{f}::pin_args(xs, c, v)"),
            format!("[owned_pin::read_word({f}(xs, c, v).value), owned_pin::write_result({f}(xs, c, v).after)]")),
        ([Seq(SeqElem::Word(8)), Word(8), Word(8), Word(8)], [Word(8)]) => (
            "xs: List<u64>, c, i, d: u64, fits: xs.len() < Nat::pow(2, 64)", "xs, c, i, d, fits",
            format!("{f}::pin_args(xs, c, i, d)"), format!("[owned_pin::read_word({f}(xs, c, i, d))]")),
        ([Seq(SeqElem::Word(8))], [Word(8)]) => (
            "xs: List<u64>, fits: xs.len() < Nat::pow(2, 64)", "xs, fits",
            "owned_pin_loop::fold_args(xs)".into(), format!("[owned_pin::read_word({f}(xs))]")),
        ([Seq(SeqElem::Word(8))], [Word(8), Word(8), Word(8)]) => {
            let fields = ["min_v", "max_v", "sum_v"].map(|k| format!("{f}(xs).{k}"));
            triple = Some(fields.join(", "));
            ("xs: List<u64>, fits: xs.len() < Nat::pow(2, 64)", "xs, fits", "owned_pin_loop::fold_args(xs)".into(),
                format!("[{}]", fields.map(|field| format!("owned_pin::read_word({field})")).join(", ")))
        }
        ([Seq(SeqElem::Word(8)), Seq(SeqElem::Word(8))], []) if params[1].mode == Mode::Write => (
            "keys, dst: List<u64>, small: keys.len() < Nat::pow(2, 64), fits: dst.len() < Nat::pow(2, 64)", "keys, dst, small, fits",
            "owned_pin_mut_loop::update_args(keys, dst)".into(), format!("[owned_pin::write_result({f}(keys, dst).after)]")),
        // pin_pair generates the packed constructor and the source call in
        // f::pin_result, including any type arguments of a generic record.
        ([Record(widths)], [Word(8)]) if widths == &[1, 8] => (
            "x: u8, y: u64", "x, y", format!("{f}::pin_args(x, y)"),
            format!("[owned_pin_words::pin_word(spec_tys({f}::schema), {f}::pin_result(x, y))]")),
        _ => return Err(format!("unsupported source proof signature for `{f}::pin`")),
    };
    Ok(Pin { formals, args, inputs, outputs, triple, function: f.to_string() })
}

impl Pin {
    pub(super) fn emit(&self, p: &str, adapter: Option<&image::SysvPrefix<'_>>) -> String {
        let Self { formals, args, inputs, outputs, triple, function } = self;
        let machine = "fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<u8>, origin: u64,
    stack: Stack<M>(fetch, data), top: Nat, spans: Spans, blocks: Blocks";
        let actual = "fetch, data, last, origin, stack, top, spans, blocks";
        let at = format!("spec_tys({p}_ds()), spec_prog(spec_tys({p}_ds()), spec_strs({p}_ds()), {p}_pf(), spec_dflt({p}_ds()), spec_quiet({p}_pf())),
        {p}_q(), Site<M>(fetch, data, {p}_started().program, last, origin), stack, top, spans, blocks,
        {inputs}");
        let mut text = format!("
// The result of the source function, including any caller write-back.
theorem {p}_source_entry<M>({formals},
    {machine}):
    PinnedEntry<M>({at}, {outputs}) {{
    pinned_entry<M>({at}, {outputs},
        {p}_end_to_end<M>({actual}), {function}::pin({args}))
}}
");
        let Some(prefix) = adapter else { return text };
        let private = format!("{p}_source_entry<M>({args}, {actual})");
        match (&prefix.frame, triple) {
            (image::SysvFrame::Direct, None) if prefix.bytes.is_empty() && prefix.registers.is_empty() => {
                text.push_str(&format!("
theorem {p}_source_sysv_entry<M>({formals},
    {machine}):
    PinnedSysvEntry<M>({at}, {outputs}, [], []) {{
    pinned_sysv_entry<M>({at}, {outputs}, [], [],
        {private}, {p}_sysv_adapter<M>(), {p}_acyclic(), refl)
}}
"));
            }
            (image::SysvFrame::Triple, Some(fields)) => {
                let bytes = prefix.bytes.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ");
                text.push_str(&format!("
theorem {p}_source_sysv_entry<M>({formals},
    {machine}):
    PinnedSretEntry<M>({at}, {fields}, [{bytes}]) {{
    pinned_sret_entry<M>({at}, {fields}, [{bytes}],
        {private}, refl, refl, {p}_acyclic(), refl, refl)
}}
"));
            }
            _ => {}
        }
        text
    }
}
