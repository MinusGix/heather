//! Tie a label's source-level return theorem to the exact image the
//! assembler publishes. Extra exports share the root's byte proof.
//! Any type or termination premise is retained at the public boundary.

pub(super) enum ResultKind {
    Word,
    Pair,
    Indirect,
    Spans,
}

pub(super) struct Entry<'a> {
    pub image: &'a str,
    pub name: &'a str,
    pub index: usize,
    pub offset: usize,
    pub depth: u64,
}

impl Entry<'_> {
    pub(super) fn theorem(&self, formals: &str, passed: &str, kind: ResultKind, values: &str) -> String {
        let Self { image, name, index, offset, depth } = self;
        let (contract, lemma, counts, size) = match kind {
            ResultKind::Word => ("SysvWord", "sysv_word", String::new(), ""),
            ResultKind::Pair => ("SysvPair", "sysv_pair", String::new(), "refl, "),
            ResultKind::Indirect => ("SysvIndirect", "sysv_indirect", format!("{image}_counts(), "), "trivial, "),
            ResultKind::Spans => ("SysvSpans", "sysv_spans", String::new(), ""),
        };
        let args = if formals.is_empty() { "" } else { ", " };
        format!("
theorem {name}_sysv_entry<M>(machine: Machine<M>{args}{formals}):
    {contract}<M>(machine, {image}_upto_0(), {offset}, {depth}, {values}) {{
    {lemma}<M>({image}_code(), machine, {index}, {image}_upto_0(), {offset}, {depth}, {counts}{values},
        {image}_bytes(), {name}_entry_at(), {size}{name}_returns<M>(machine{args}{passed}))
}}
")
    }
}
