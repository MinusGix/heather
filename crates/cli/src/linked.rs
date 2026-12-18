//! The Rust side of an export `crates/linked` links: its declaration,
//! generated (docs/native/native-library-exports-design.md §6).
//!
//! `compile-x86` states what its code takes in the assembly it writes
//! ([`header`]: which arguments are words and which are spans, and the stack
//! the certificate asks for), from the same values its certificate's
//! `_returns` and `_sysv_entry` theorems use. `crates/linked/generated/EXPORTS.tsv`
//! names each export's parameters. [`exports_rs`] writes
//! `generated/exports.rs` from the two: the `global_asm!` of every file, a
//! `safe fn` for a function of words, and for a function over a span an
//! `unsafe` declaration over a pointer and a length with a safe wrapper
//! over `&[u8]`, or `&mut [u8]` where the code stores into the span, its
//! `SAFETY` comment the theorem's premises in order. [`owned_rs`] emits
//! the corresponding module for owned functions. The tests in
//! `crates/cli/tests/linked_exports.rs` check both generated modules and
//! `tests/native_linked.rs` checks the assembly and public certificates.
//!
//! Exports that share callees are one program: a row's fourth column names
//! the export whose program it is a function of, and its code is a second
//! label in that export's file, stated there with a signature of its own
//! (§6.3). Nothing is linked for such a row but the declaration.
//!
//! A row names the function as Heather does, and a method by its path
//! (`List::raise_letters`, `Sha256::update`); its symbol is the label, the
//! file stem and the Rust name. A plain function is its own symbol; a
//! method's is derived ([`symbol_of`]: each segment in snake case, joined by
//! `_`, so `Sha256::update` is `sha256_update`), or written before the path
//! as `<symbol> = <path>`. Two rows with one symbol are refused, naming both.
//!
//! A parameter list that disagrees with the code's own signature (a span
//! where the code takes a word, a parameter too few) is refused here, so a
//! declaration cannot pass a pointer where the certificate says a count.

/// What an argument is to the compiled code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// A 64-bit word, in one register.
    Word,
    /// A span of bytes the code reads: two words, its address then its
    /// length.
    Span,
    /// A span of bytes the code may store into as well: the same two words,
    /// under a lending that lets the span be written.
    SpanMut,
}

impl Kind {
    fn name(self) -> &'static str {
        match self { Kind::Word => "word", Kind::Span => "span", Kind::SpanMut => "span mut" }
    }

    fn named(name: &str) -> Option<Kind> {
        [Kind::Word, Kind::Span, Kind::SpanMut].into_iter().find(|kind| kind.name() == name)
    }
}

/// What a compiled function takes and needs, as its certificate states it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Signature {
    pub kinds: Vec<Kind>,
    /// Bytes of stack below the return address the `_returns` theorem asks
    /// for.
    pub stack: u64,
    /// How many words it returns: one in RAX, or two in RAX and RDX (a
    /// record of two words, docs/native/runtime-fn-setups-design.md §16.16),
    /// or more into a structure whose address the caller passes before the
    /// arguments and gets back in RAX (§16.20).
    pub results: usize,
}

/// The lines of an assembly file that state `signature`, as `compile-x86`
/// writes them and [`Signature::read`] reads them: two for each symbol the
/// file exports, the stack's after the signature's.
pub fn header(symbol: &str, signature: &Signature) -> String {
    let kinds: Vec<&str> = signature.kinds.iter().map(|kind| kind.name()).collect();
    let results = match signature.results {
        n if n > 2 => format!("[word; {n}] in memory"),
        n => vec!["word"; n.max(1)].join(", "),
    };
    format!("# signature: {symbol}({}) -> {results}\n# stack: {} bytes below the return address\n", kinds.join(", "), signature.stack)
}

impl Signature {
    /// The signature `assembly` states for `symbol`, one of the symbols it
    /// exports.
    pub fn read(assembly: &str, symbol: &str) -> Result<Signature, String> {
        let missing = |what: &str| format!("the assembly read for `{symbol}` states no {what}: it is not what this compiler writes (run scripts/linked)");
        let mut lines = assembly.lines().skip_while(|line| line.strip_prefix("# signature: ")
            .and_then(|rest| rest.strip_prefix(symbol)).is_none_or(|rest| !rest.starts_with('(')));
        let line = lines.next().and_then(|line| line.strip_prefix("# signature: ")).ok_or_else(|| missing("signature of its own"))?;
        let (kinds, results) = line.strip_prefix(symbol).and_then(|rest| rest.strip_prefix('('))
            .and_then(|rest| rest.strip_suffix(") -> word, word").map(|kinds| (kinds, 2)).or_else(|| rest.strip_suffix(") -> word").map(|kinds| (kinds, 1)))
                .or_else(|| rest.strip_suffix("] in memory").and_then(|rest| rest.rsplit_once(") -> [word; "))
                    .and_then(|(kinds, n)| n.parse::<usize>().ok().filter(|n| *n > 2).map(|n| (kinds, n)))))
            .ok_or_else(|| missing("signature of its own"))?;
        let kinds = kinds.split(',').map(str::trim).filter(|kind| !kind.is_empty())
            .map(|kind| Kind::named(kind).ok_or_else(|| format!("`{symbol}`'s signature: `{kind}` is no kind of argument")))
            .collect::<Result<Vec<_>, _>>()?;
        let stack = lines.next().and_then(|line| line.strip_prefix("# stack: "))
            .and_then(|rest| rest.split(' ').next()).and_then(|bytes| bytes.parse().ok()).ok_or_else(|| missing("stack"))?;
        Ok(Signature { kinds, stack, results })
    }
}

/// Whether `name` is an ASCII C/assembly identifier: what a symbol, a
/// parameter's name and each segment of a function's path must be.
pub fn identifier(name: &str) -> bool {
    !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !name.starts_with(|c: char| c.is_ascii_digit())
}

/// The symbol a function is exported under when its row writes none: a
/// plain function's own name, a method's path with each segment in snake
/// case and joined by `_` (`Sha256::update` is `sha256_update`,
/// `List::raise_letters` is `list_raise_letters`, `HashMap::get` is
/// `hash_map_get`). `None` where a segment is not an identifier.
pub fn symbol_of(function: &str) -> Option<String> {
    let segments: Vec<&str> = function.split("::").collect();
    if !segments.iter().all(|segment| identifier(segment)) { return None; }
    let snake = |segment: &str| {
        let chars: Vec<char> = segment.chars().collect();
        let mut out = String::new();
        for (i, &c) in chars.iter().enumerate() {
            // A capital starts a word after a lower-case letter or a digit,
            // and ends a run of capitals where a lower-case letter follows:
            // `HTTPServer` is `http_server`.
            let starts = c.is_ascii_uppercase() && i > 0 && (!chars[i - 1].is_ascii_uppercase() && chars[i - 1] != '_'
                || chars[i - 1].is_ascii_uppercase() && chars.get(i + 1).is_some_and(|next| next.is_ascii_lowercase()));
            if starts { out.push('_'); }
            out.push(c.to_ascii_lowercase());
        }
        out
    };
    Some(segments.iter().map(|segment| snake(segment)).collect::<Vec<_>>().join("_"))
}

/// A row of `EXPORTS.tsv`: the source module, the `runtime fn` in it and
/// the symbol it is exported under, its parameters as the Rust declaration
/// names them, and for a function exported from another export's program,
/// that export (by its symbol).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Export {
    pub module: String,
    /// The function as Heather names it in its module: `f`, or a method's
    /// path, `List::raise_letters`.
    pub function: String,
    /// The label, the file stem and the Rust name.
    pub symbol: String,
    pub parameters: Vec<(String, Kind)>,
    /// The export whose program this function is an entry of: its code is a
    /// label in that export's assembly file, and it has no file of its own.
    pub within: Option<String>,
}

impl Export {
    /// The export whose assembly file holds this one's code: itself, or the
    /// one it is an entry of.
    pub fn file(&self) -> &str { self.within.as_deref().unwrap_or(&self.symbol) }

    /// The function as `compile-x86 --entry` names it: its module, which is
    /// its file's stem, and its name.
    pub fn entry(&self) -> String {
        let stem = std::path::Path::new(&self.module).file_stem().and_then(|stem| stem.to_str()).unwrap_or_default();
        format!("{stem}::{}", self.function)
    }
}

/// The table's rows. A row is `<module>\t<function>\t<parameters>`: the
/// function a plain one's name, a method's path, or `<symbol> = <path>`;
/// the parameters separated by commas, each a name, a span's followed by
/// `: span`, or by `: span mut` where the function stores into it (a
/// `mut self` receiver that is a span is one of these); and a fourth column
/// where the function is an entry of another row's program, that row's
/// symbol.
pub fn exports(manifest: &str) -> Result<Vec<Export>, String> {
    let mut rows = Vec::new();
    for line in manifest.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
        let bad = || format!("EXPORTS.tsv: `{line}` is not `<module>\\t<function>\\t<parameters>`, with `\\t<export>` after it for an entry of that export's program");
        let mut columns = line.split('\t');
        let (Some(module), Some(function), Some(parameters), within, None) = (columns.next(), columns.next(), columns.next(), columns.next(), columns.next()) else {
            return Err(bad());
        };
        // The symbol written before the path, or the one the path derives.
        let (symbol, function) = match function.split_once('=') {
            Some((symbol, path)) => (Some(symbol.trim()).filter(|symbol| identifier(symbol)).map(str::to_string), path.trim()),
            None => (symbol_of(function), function),
        };
        let Some(symbol) = symbol.filter(|_| symbol_of(function).is_some()) else {
            return Err(format!("EXPORTS.tsv: `{line}`: the function is a name or a method's path (`Type::method`), each segment an \
                ASCII identifier, and a symbol written before it as `<symbol> = <path>` is one"));
        };
        if within.is_some_and(|within| !identifier(within)) { return Err(bad()); }
        if within.is_some() && function.contains("::") {
            return Err(format!("EXPORTS.tsv: `{function}` is a method, and an entry of another export's program is a plain function \
                (`compile-x86 --entry`, issues/linked-program-entries-limits.md)"));
        }
        let mut named = Vec::new();
        for parameter in parameters.split(',').map(str::trim).filter(|parameter| !parameter.is_empty()) {
            let (name, kind) = match parameter.split_once(':') {
                None => (parameter, Kind::Word),
                Some((name, kind)) => match Kind::named(kind.trim()).filter(|kind| *kind != Kind::Word) {
                    Some(kind) => (name.trim(), kind),
                    None => return Err(format!("EXPORTS.tsv: `{function}`: `{}` is no kind of parameter (a word is a bare name, a span \
                        `name: span`, one the function stores into `name: span mut`)", kind.trim())),
                },
            };
            if !identifier(name) || named.iter().any(|(earlier, _)| earlier == name) {
                return Err(format!("EXPORTS.tsv: `{function}`: `{name}` is not a parameter's name, or is one twice"));
            }
            named.push((name.to_string(), kind));
        }
        if let Some(other) = rows.iter().find(|row: &&Export| row.symbol == symbol) {
            return Err(if other.function == function && other.module == module { format!("EXPORTS.tsv lists `{function}` twice") } else {
                format!("EXPORTS.tsv: `{function}` of `{module}` and `{}` of `{}` are both exported as `{symbol}`: write another symbol \
                    before one of them, as `<symbol> = {function}`", other.function, other.module)
            });
        }
        rows.push(Export { module: module.to_string(), function: function.to_string(), symbol, parameters: named, within: within.map(str::to_string) });
    }
    // An entry is of a program that has a file: a row with no fourth column.
    for row in &rows {
        let Some(within) = &row.within else { continue };
        match rows.iter().find(|other| other.symbol == *within) {
            None => return Err(format!("EXPORTS.tsv: `{}` is an entry of `{within}`, which is no row's symbol", row.function)),
            Some(other) if other.within.is_some() => return Err(format!("EXPORTS.tsv: `{}` is an entry of `{within}`, which is itself an entry of `{}`: \
                name the export that has the file", row.function, other.file())),
            Some(_) => {}
        }
    }
    Ok(rows)
}

/// `generated/exports.rs`: every export of `manifest` linked and declared,
/// against the signature its assembly file states (`assembly(function)`,
/// the function the one whose program it is: a row's own, or the export it
/// is an entry of).
pub fn exports_rs(manifest: &str, assembly: &dyn Fn(&str) -> Result<String, String>) -> Result<String, String> {
    let rows = exports(manifest)?;
    let mut links = String::new();
    let mut words = String::new();
    let mut raw = String::new();
    let mut wrappers = String::new();
    for row in &rows {
        // The symbol is the label and the Rust name; the doc names the
        // function as Heather does.
        let function = &row.symbol;
        let signature = Signature::read(&assembly(row.file())?, function)?;
        let named: Vec<Kind> = row.parameters.iter().map(|(_, kind)| *kind).collect();
        if named != signature.kinds {
            let list = |kinds: &[Kind]| kinds.iter().map(|kind| kind.name()).collect::<Vec<_>>().join(", ");
            return Err(format!("EXPORTS.tsv declares `{function}({})`, and its compiled code takes `({})`", list(&named), list(&signature.kinds)));
        }
        // An entry's code is in the file of the export it is an entry of.
        if row.within.is_none() { links.push_str(&format!("linked!(\"{function}.s\");\n")); }
        let doc = match &row.within {
            None => format!("/// `{}` of `{}`. STACK: {} bytes.", row.function, row.module, signature.stack),
            Some(within) => format!("/// `{}` of `{}`, a function of `{within}`'s program. STACK: {} bytes.", row.function, row.module, signature.stack),
        };
        if named.iter().all(|kind| *kind == Kind::Word) {
            let parameters: Vec<String> = row.parameters.iter().map(|(name, _)| format!("{name}: u64")).collect();
            words.push_str(&format!("    {doc}\n    pub safe fn {function}({}) -> u64;\n", parameters.join(", ")));
            continue;
        }
        let mut declared = Vec::new();
        let mut taken = Vec::new();
        let mut passed = Vec::new();
        let mut spans = Vec::new();
        let mut written = Vec::new();
        for (name, kind) in &row.parameters {
            match kind {
                Kind::Word => {
                    declared.push(format!("{name}: u64"));
                    taken.push(format!("{name}: u64"));
                    passed.push(name.clone());
                }
                Kind::Span => {
                    declared.push(format!("{name}: *const u8"));
                    declared.push(format!("{name}_length: u64"));
                    taken.push(format!("{name}: &[u8]"));
                    passed.push(format!("{name}.as_ptr()"));
                    passed.push(format!("{name}.len() as u64"));
                    spans.push(format!("`{name}`"));
                }
                Kind::SpanMut => {
                    declared.push(format!("{name}: *mut u8"));
                    declared.push(format!("{name}_length: u64"));
                    taken.push(format!("{name}: &mut [u8]"));
                    passed.push(format!("{name}.as_mut_ptr()"));
                    passed.push(format!("{name}.len() as u64"));
                    spans.push(format!("`{name}`"));
                    written.push(format!("`{name}`"));
                }
            }
        }
        raw.push_str(&format!("        pub unsafe fn {function}({}) -> u64;\n", declared.join(", ")));
        let span = if spans.len() == 1 { format!("the span {}", spans[0]) } else { format!("the spans {}", spans.join(", ")) };
        // What a lending to write asks besides, where the code stores.
        let writing = if written.is_empty() { String::new() } else { format!("
    // - the bytes of {} may be stored into, and a byte stored there reads
    //   back and changes no other byte of a span, no word of the stack and
    //   none of the code (`Loan::writable`, `stored`, `apart`, `keeps`,
    //   `keeps_code`): a `&mut [u8]` is writable memory nothing else
    //   borrows for the whole call, so it shares no byte with another
    //   argument, with the stack below this call or with the program's
    //   code. The code stores into no other span (the lending's marks).", written.join(", ")) };
        wrappers.push_str(&format!("
{doc}
pub fn {function}({taken}) -> u64 {{
    // SAFETY (`{function}_native_sysv_entry` applies
    // `{function}_native_returns` to this entry):
    // - the arguments are passed (`Stack::Passed`): six in their registers
    //   and the rest above the return address, as the C ABI passes them;
    //   the declaration's order is the table's, which the gate holds to the
    //   code's signature.
    // - each span's two words are its address and its length (`Borrow::words`):
    //   its pointer and `len()`, for {span}.
    // - the bytes are readable there for the whole call (`Stack::InMemory`):
    //   a slice is live, initialised memory while it is borrowed, and an
    //   empty one is read nowhere.
    // - no word the callee stores below this call's return address changes
    //   them, and they end below 2^47 (`Loan::under`, `Loan::canonical`):
    //   borrowed memory is never the unused stack below RSP, and Linux maps
    //   nothing of a process above 2^47 unless it asks for that by a hint.{writing}
    // The stack's room is the platform's to give, as for a function of
    // words (the crate's comment).
    unsafe {{ raw::{function}({passed}) }}
}}
", taken = taken.join(", "), passed = passed.join(", ")));
    }
    let mut text = String::from("// Generated by `scripts/linked` from `EXPORTS.tsv` and the signature each
// assembly file states. Not edited: `crates/cli/tests/linked_exports.rs`
// holds this file to its generator (`heather_cli::linked::exports_rs`).
//
// This module and `owned.rs` link the compiler's bytes via `global_asm!`
// and declare the functions they contain.

// Each file is the compiler's output, verbatim (`options(raw)`: the text is
// assembly, not a format string). It selects `.text` itself and ends in a
// `.note.GNU-stack` section, so it is bracketed to leave the assembler
// where it was.
macro_rules! linked {
    ($file:literal) => {
        core::arch::global_asm!(
            \".pushsection .text\",
            include_str!($file),
            \".popsection\",
            options(raw)
        );
    };
}
");
    text.push_str(&links);
    if !words.is_empty() {
        text.push_str(&format!("
// Functions of words, declared `safe` on the strength of their certificates
// (the crate's comment): nothing a caller passes can make the call
// misbehave, and the unproved part is the platform's, not the callee's.
unsafe extern \"sysv64\" {{
{words}}}
"));
    }
    if !raw.is_empty() {
        text.push_str(&format!("
// Functions over a span, as the code takes them: each span its address and
// its length. `unsafe`, because the certificate holds only where the two
// words are a span of readable bytes, writable where the code stores; the
// wrappers below are where that is so.
mod raw {{
    unsafe extern \"sysv64\" {{
{raw}    }}
}}
{wrappers}"));
    }
    Ok(text)
}

// ---------------------------------------------------------------------------
// `owned fn` exports (`OWNED.tsv`, `generated/owned.rs`)

/// How a single machine word is surfaced in Rust by `crates/linked`:
/// unsigned by default (`u8`..`u64`), signed for `SInt(w)` (`i8`..`i64`), or a
/// niche-packed `Option` (`PackedRepr<Option<T>>(w)`, `None` at `niche`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WordAbi {
    Unsigned(u8),
    Signed(u8),
    OptionNiche { bytes: u8, niche: u64 },
}

impl WordAbi {
    pub fn bytes(self) -> u8 {
        match self {
            WordAbi::Unsigned(b) | WordAbi::Signed(b) | WordAbi::OptionNiche { bytes: b, .. } => b,
        }
    }

    fn unsigned_ty(bytes: u8) -> String { format!("u{}", bytes as u32 * 8) }
    fn signed_ty(bytes: u8) -> String { format!("i{}", bytes as u32 * 8) }
    fn nonzero_ty(bytes: u8) -> String { format!("core::num::NonZeroU{}", bytes as u32 * 8) }

    fn param_ty(self) -> String {
        match self {
            WordAbi::Unsigned(b) => Self::unsigned_ty(b),
            WordAbi::Signed(b) => Self::signed_ty(b),
            WordAbi::OptionNiche { bytes, niche: 0 } => format!("Option<{}>", Self::nonzero_ty(bytes)),
            WordAbi::OptionNiche { bytes, .. } => format!("Option<{}>", Self::unsigned_ty(bytes)),
        }
    }

    fn result_ty(self) -> String {
        match self {
            WordAbi::Unsigned(b) => Self::unsigned_ty(b),
            WordAbi::Signed(b) => Self::signed_ty(b),
            WordAbi::OptionNiche { bytes, .. } => format!("Option<{}>", Self::unsigned_ty(bytes)),
        }
    }

    fn seq_elem_ty(self) -> String {
        match self {
            WordAbi::Unsigned(b) => Self::unsigned_ty(b),
            WordAbi::Signed(b) => Self::signed_ty(b),
            WordAbi::OptionNiche { bytes, .. } => Self::unsigned_ty(bytes),
        }
    }

    fn encode_arg(self, name: &str) -> String {
        match self {
            WordAbi::Unsigned(_) => name.to_string(),
            WordAbi::Signed(b) => format!("{name} as {}", Self::unsigned_ty(b)),
            WordAbi::OptionNiche { niche: 0, .. } => format!("match {name} {{ None => 0, Some(v) => v.get() }}"),
            WordAbi::OptionNiche { bytes, niche } => format!("match {name} {{ None => {niche}{}, Some(v) => v }}", Self::unsigned_ty(bytes)),
        }
    }

    fn decode_result(self, expr: &str, narrow_from_u64: bool) -> String {
        match self {
            WordAbi::Unsigned(b) => if narrow_from_u64 { format!("{expr} as {}", Self::unsigned_ty(b)) } else { expr.to_string() },
            WordAbi::Signed(b) => if narrow_from_u64 { format!("{expr} as {}", Self::signed_ty(b)) } else { format!("({expr}) as {}", Self::signed_ty(b)) },
            WordAbi::OptionNiche { bytes, niche } => {
                let u = Self::unsigned_ty(bytes);
                let val = if narrow_from_u64 { format!("({expr} as {u})") } else { expr.to_string() };
                format!("{{ let raw_v = {val}; if raw_v == {niche}{u} {{ None }} else {{ Some(raw_v) }} }}")
            }
        }
    }

    fn decode_param(self, expr: &str, narrow_from_u64: bool) -> String {
        match self {
            WordAbi::OptionNiche { bytes, niche: 0 } => {
                let u = Self::unsigned_ty(bytes);
                let val = if narrow_from_u64 { format!("({expr} as {u})") } else { expr.to_string() };
                format!("{}::new({val})", Self::nonzero_ty(bytes))
            }
            _ => self.decode_result(expr, narrow_from_u64),
        }
    }
}

/// One parameter of a linked `owned fn`, as its `.s` file states it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum OwnedParam {
    /// A single machine word (`u8`..`u64`, `i8`..`i64`, or niche `Option`).
    Word(WordAbi),
    /// A mutable word parameter (`&mut u8`..`&mut u64`, `&mut i8`..`&mut i64`,
    /// or `&mut Option<...>`): passed by value into the raw entry and returned
    /// among the entry's answer words, then written back by the safe wrapper.
    WordMut(WordAbi),
    /// A sequence of words, lent to read (`&[uN]`/`&[iN]`) or to write
    /// (`&mut [uN]`/`&mut [iN]`): two words, its first element's address
    /// and its element count.
    Seq { elem: WordAbi, write: bool },
    /// A sequence of tightly-packed word records (`&[{u8, u32, u32}]` or
    /// `&mut [{u32, i64}]`): two words, the base byte pointer and element count.
    SeqRecord { fields: Vec<WordAbi>, write: bool },
    /// A packed record of words (`&{u64, u32}` or `&mut {u64, i64}`):
    /// one address word pointing to the fields tightly packed in order.
    Record { fields: Vec<WordAbi>, write: bool },
}

/// One SoA-flattened record parameter reconstructed from `# soa: <name>(<f0>, ...)`.
/// Its fields correspond to the contiguous parameter slice
/// `params[start .. start + fields.len()]`, named `<name>_<field>`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SoaGroup {
    pub name: String,
    pub start: usize,
    pub fields: Vec<String>,
}

/// What an `owned fn`'s `.s` file states of its symbol: the signature
/// (`owned_image::signature` at the symbol) and the stack line
/// (`owned_image::SysvStack::line`), both written by `heather compile-owned
/// --asm` from what it read off the lowering its certificate states.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OwnedSignature {
    pub params: Vec<(String, OwnedParam)>,
    /// Each answer word's ABI: 0..=9 words (0 = void, 1 = RAX, 2 = RAX+RDX,
    /// 3..=9 = System V `sret`).
    pub results: Vec<WordAbi>,
    /// Optional SoA record parameter groupings stated by `# soa:`.
    pub soa_groups: Vec<SoaGroup>,
    /// Reconstructed from the signature, scratch arrays and public header.
    pub stack: crate::owned_image::SysvStack,
    /// Whether the certificate states the precondition in closed form
    /// (`<p>_pres_total`, `SpecTotal`): `spec_pres` at every argument list a
    /// Rust caller's words and slices make. Without it the wrapper is
    /// `unsafe`, its caller owing the precondition.
    pub closed: bool,
}

/// The bytes of a word type the signature names (`u8` … `u64`).
fn word_bytes(ty: &str) -> Option<u8> {
    match ty { "u8" => Some(1), "u16" => Some(2), "u32" => Some(4), "u64" => Some(8), _ => None }
}

/// Parse an ABI word spelling (`uN`, `iN`, or `Option<uN, niche=K>`).
fn parse_word_abi(ty: &str) -> Option<WordAbi> {
    if let Some(b) = word_bytes(ty) {
        return Some(WordAbi::Unsigned(b));
    }
    match ty {
        "i8" => return Some(WordAbi::Signed(1)),
        "i16" => return Some(WordAbi::Signed(2)),
        "i32" => return Some(WordAbi::Signed(4)),
        "i64" => return Some(WordAbi::Signed(8)),
        _ => {}
    }
    let inner = ty.strip_prefix("Option<")?.strip_suffix('>')?;
    let (wty, nspec) = inner.split_once(", niche=")?;
    let bytes = word_bytes(wty.trim())?;
    let niche = nspec.trim().parse::<u64>().ok()?;
    if bytes < 8 && (niche >> (bytes as u32 * 8)) != 0 {
        return None;
    }
    Some(WordAbi::OptionNiche { bytes, niche })
}

/// Split `s` on top-level `", "` separators outside `{…}`, `<…>`, and `[…]`.
fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'{' | b'<' | b'[' | b'(' => depth += 1,
            b'}' | b'>' | b']' | b')' => depth -= 1,
            b',' if depth == 0 => {
                let piece = s[start..i].trim();
                if !piece.is_empty() { parts.push(piece); }
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = s[start..].trim();
    if !tail.is_empty() { parts.push(tail); }
    parts
}

/// Whether `fields` (packed with zero padding, as `placement.hthr`'s
/// `fields_offset` lays out `LRecord`) are all naturally aligned so Rust's
/// `#[repr(C)]` has identical field offsets with no interior padding.
fn record_naturally_aligned(fields: &[WordAbi]) -> bool {
    let mut offset = 0usize;
    for &f in fields {
        let align = f.bytes() as usize;
        if align == 0 || !offset.is_multiple_of(align) {
            return false;
        }
        offset += align;
    }
    true
}

/// Whether `fields` can be placed in a `#[repr(C)]` slice element struct
/// (`&[T]` / `&mut [T]`) whose Rust stride `size_of::<T>()` matches
/// `placement`'s tightly-packed stride: requires both natural field alignment
/// AND zero trailing padding (`total_bytes % max_align == 0`).
fn slice_record_naturally_aligned(fields: &[WordAbi]) -> bool {
    let mut offset = 0usize;
    let mut max_align = 1usize;
    for &f in fields {
        let align = f.bytes() as usize;
        if align == 0 || !offset.is_multiple_of(align) {
            return false;
        }
        max_align = max_align.max(align);
        offset += align;
    }
    offset > 0 && offset.is_multiple_of(max_align)
}

/// Rust's keywords a parameter may not be named by, even raw.
const NOT_RAW: &[&str] = &["self", "Self", "super", "crate", "_"];
/// Rust's keywords, written raw where a parameter is named by one.
const KEYWORDS: &[&str] = &["as", "break", "const", "continue", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop",
    "match", "mod", "move", "mut", "pub", "ref", "return", "static", "struct", "trait", "true", "type", "unsafe", "use", "where", "while", "async",
    "await", "dyn", "abstract", "become", "box", "do", "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen"];

impl OwnedSignature {
    /// The signature `assembly` states for `symbol`. A parameter or answer
    /// `crates/linked` does not take yet is refused by name: a sequence taken
    /// by `move`, an answer that is a view, or more than nine answer words.
    pub fn read(assembly: &str, symbol: &str) -> Result<OwnedSignature, String> {
        let missing = |what: &str| format!("the assembly read for `{symbol}` states no {what}: it is not what `heather compile-owned --asm` writes (run scripts/linked)");
        // One owned program has one public label. Never pick the first
        // of two conflicting safety claims for a Rust wrapper.
        let field = |key: &str| {
            let mut lines = assembly.lines().filter_map(|line| line.strip_prefix(key));
            let value = lines.next();
            if lines.next().is_some() { return Err(format!("`{symbol}`: duplicate `{}`", key.trim())); }
            Ok(value)
        };
        let line = field("# signature: ")?.and_then(|s| s.strip_prefix(symbol))
            .and_then(|s| s.strip_prefix('(')).ok_or_else(|| missing("signature"))?;
        // `(…) -> u64`, `(…) -> (u64, u32)`, or `(…)` with no answer: no
        // parameter's type holds a parenthesis.
        let (params, answer) = match line.split_once(") -> ") {
            Some((params, answer)) => (params, answer.strip_prefix('(').and_then(|pair| pair.strip_suffix(')')).unwrap_or(answer)),
            None => (line.strip_suffix(')').ok_or_else(|| missing("signature"))?, ""),
        };
        let not_yet = |what: String| format!("`{symbol}` {what}: crates/linked exports an `owned fn` over words, sequences of words, and records of words lent to read or write, \
            answering at most nine words (issues/owned-linked-exports.md)");
        let mut named = Vec::new();
        for param in split_top_level_commas(params) {
            let (name, ty) = param.split_once(": ").ok_or_else(|| missing("signature"))?;
            if !identifier(name) || NOT_RAW.contains(&name) || named.iter().any(|(earlier, _)| earlier == name) {
                return Err(format!("`{symbol}`'s parameter `{name}` is no Rust parameter's name, or is one twice"));
            }
            let seq = |ty: &str| ty.strip_prefix('[').and_then(|ty| ty.strip_suffix(']')).and_then(word_bytes);
            let rec = |ty: &str| -> Option<Vec<WordAbi>> {
                let inner = ty.strip_prefix('{')?.strip_suffix('}')?;
                let fields: Option<Vec<WordAbi>> = inner.split(", ").filter(|f| !f.is_empty()).map(|f| word_bytes(f).map(WordAbi::Unsigned)).collect();
                fields.filter(|fs| !fs.is_empty())
            };
            let seq_rec = |ty: &str| ty.strip_prefix('[').and_then(|ty| ty.strip_suffix(']')).and_then(&rec);
            let param = if let Some(bytes) = word_bytes(ty) {
                OwnedParam::Word(WordAbi::Unsigned(bytes))
            } else if let Some(bytes) = ty.strip_prefix("&mut ").and_then(word_bytes) {
                OwnedParam::WordMut(WordAbi::Unsigned(bytes))
            } else if let Some(elem) = ty.strip_prefix("&mut ").and_then(seq) {
                OwnedParam::Seq { elem: WordAbi::Unsigned(elem), write: true }
            } else if let Some(elem) = ty.strip_prefix('&').and_then(seq) {
                OwnedParam::Seq { elem: WordAbi::Unsigned(elem), write: false }
            } else if let Some(fields) = ty.strip_prefix("&mut ").and_then(seq_rec) {
                OwnedParam::SeqRecord { fields, write: true }
            } else if let Some(fields) = ty.strip_prefix('&').and_then(seq_rec) {
                OwnedParam::SeqRecord { fields, write: false }
            } else if let Some(fields) = ty.strip_prefix("&mut ").and_then(rec) {
                OwnedParam::Record { fields, write: true }
            } else if let Some(fields) = ty.strip_prefix('&').and_then(rec) {
                OwnedParam::Record { fields, write: false }
            } else {
                return Err(not_yet(format!("takes `{name}: {ty}`")));
            };
            named.push((name.to_string(), param));
        }
        let mut results: Vec<WordAbi> = match answer {
            "" => Vec::new(),
            answer => split_top_level_commas(answer)
                .into_iter()
                .map(|ty| word_bytes(ty).map(WordAbi::Unsigned).ok_or_else(|| not_yet(format!("answers `{answer}`"))))
                .collect::<Result<Vec<_>, _>>()?,
        };
        let mut_word_count = named.iter().filter(|(_, p)| matches!(p, OwnedParam::WordMut(_))).count();
        if results.len() + mut_word_count > crate::owned_image::RESULT_REGISTERS.len() {
            return Err(not_yet(format!("answers {} words", results.len() + mut_word_count)));
        }
        // Optional `# abi: (<p0>, ...) -> <r>` overlay emitted for `SInt(w)`
        // and niche-packed `Option` signatures: refine `WordAbi` while holding
        // every byte width and borrow mode to `# signature:`.
        if let Some(abi_line) = field("# abi: ")? {
            let abi_rest = abi_line.strip_prefix('(').ok_or_else(|| format!("`{symbol}`: malformed `# abi:` line"))?;
            let (abi_params, abi_ans) = match abi_rest.split_once(") -> ") {
                Some((ps, ans)) => (ps, ans.strip_prefix('(').and_then(|p| p.strip_suffix(')')).unwrap_or(ans)),
                None => (abi_rest.strip_suffix(')').ok_or_else(|| format!("`{symbol}`: malformed `# abi:` line"))?, ""),
            };
            let abi_ps = split_top_level_commas(abi_params);
            if abi_ps.len() != named.len() {
                return Err(format!("`{symbol}`: `# abi:` parameter count ({}) does not match `# signature:` ({})", abi_ps.len(), named.len()));
            }
            for ((_, param), abi_ty) in named.iter_mut().zip(abi_ps) {
                match param {
                    OwnedParam::Word(w) => {
                        let parsed = parse_word_abi(abi_ty).ok_or_else(|| format!("`{symbol}`: invalid `# abi:` word `{abi_ty}`"))?;
                        if parsed.bytes() != w.bytes() {
                            return Err(format!("`{symbol}`: `# abi:` word `{abi_ty}` width mismatch"));
                        }
                        *w = parsed;
                    }
                    OwnedParam::WordMut(w) => {
                        let inner = abi_ty.strip_prefix("&mut ")
                            .ok_or_else(|| format!("`{symbol}`: invalid `# abi:` mutable word `{abi_ty}`"))?;
                        let parsed = parse_word_abi(inner).ok_or_else(|| format!("`{symbol}`: invalid `# abi:` word `{inner}`"))?;
                        if parsed.bytes() != w.bytes() {
                            return Err(format!("`{symbol}`: `# abi:` word `{abi_ty}` width mismatch"));
                        }
                        *w = parsed;
                    }
                    OwnedParam::Seq { elem, write } => {
                        let prefix = if *write { "&mut [" } else { "&[" };
                        let inner = abi_ty.strip_prefix(prefix).and_then(|s| s.strip_suffix(']'))
                            .ok_or_else(|| format!("`{symbol}`: invalid `# abi:` sequence `{abi_ty}`"))?;
                        let parsed = parse_word_abi(inner).ok_or_else(|| format!("`{symbol}`: invalid `# abi:` element `{inner}`"))?;
                        if parsed.bytes() != elem.bytes() {
                            return Err(format!("`{symbol}`: `# abi:` sequence `{abi_ty}` element width mismatch"));
                        }
                        *elem = parsed;
                    }
                    OwnedParam::SeqRecord { fields, write } => {
                        let prefix = if *write { "&mut [{" } else { "&[{" };
                        let inner = abi_ty.strip_prefix(prefix).and_then(|s| s.strip_suffix("}]"))
                            .ok_or_else(|| format!("`{symbol}`: invalid `# abi:` record sequence `{abi_ty}`"))?;
                        let fparts = split_top_level_commas(inner);
                        if fparts.len() != fields.len() {
                            return Err(format!("`{symbol}`: `# abi:` record sequence `{abi_ty}` field count mismatch"));
                        }
                        for (f, fty) in fields.iter_mut().zip(fparts) {
                            let parsed = parse_word_abi(fty).ok_or_else(|| format!("`{symbol}`: invalid `# abi:` record field `{fty}`"))?;
                            if parsed.bytes() != f.bytes() {
                                return Err(format!("`{symbol}`: `# abi:` record sequence `{abi_ty}` field width mismatch"));
                            }
                            *f = parsed;
                        }
                    }
                    OwnedParam::Record { fields, write } => {
                        let prefix = if *write { "&mut {" } else { "&{" };
                        let inner = abi_ty.strip_prefix(prefix).and_then(|s| s.strip_suffix('}'))
                            .ok_or_else(|| format!("`{symbol}`: invalid `# abi:` record `{abi_ty}`"))?;
                        let fparts = split_top_level_commas(inner);
                        if fparts.len() != fields.len() {
                            return Err(format!("`{symbol}`: `# abi:` record `{abi_ty}` field count mismatch"));
                        }
                        for (f, fty) in fields.iter_mut().zip(fparts) {
                            let parsed = parse_word_abi(fty).ok_or_else(|| format!("`{symbol}`: invalid `# abi:` record field `{fty}`"))?;
                            if parsed.bytes() != f.bytes() {
                                return Err(format!("`{symbol}`: `# abi:` record `{abi_ty}` field width mismatch"));
                            }
                            *f = parsed;
                        }
                    }
                }
            }
            let abi_rs = if abi_ans.is_empty() { Vec::new() } else { split_top_level_commas(abi_ans) };
            if abi_rs.len() != results.len() {
                return Err(format!("`{symbol}`: `# abi:` result count ({}) does not match `# signature:` ({})", abi_rs.len(), results.len()));
            }
            for (r, abi_ty) in results.iter_mut().zip(abi_rs) {
                let parsed = parse_word_abi(abi_ty).ok_or_else(|| format!("`{symbol}`: invalid `# abi:` result `{abi_ty}`"))?;
                if parsed.bytes() != r.bytes() {
                    return Err(format!("`{symbol}`: `# abi:` result `{abi_ty}` width mismatch"));
                }
                *r = parsed;
            }
        }
        // Optional `# soa: <g0>(<f0>, ...), ...` grouping metadata emitted for
        // SoA-flattened record parameters.
        let mut soa_groups: Vec<SoaGroup> = Vec::new();
        if let Some(soa_line) = field("# soa: ")? {
            let mut occupied = vec![false; named.len()];
            for spec in split_top_level_commas(soa_line) {
                let (gname, rest) = spec.split_once('(')
                    .ok_or_else(|| format!("`{symbol}`: malformed `# soa:` group `{spec}`"))?;
                let gname = gname.trim();
                let inner = rest.strip_suffix(')')
                    .ok_or_else(|| format!("`{symbol}`: malformed `# soa:` group `{spec}`"))?;
                if !identifier(gname) || NOT_RAW.contains(&gname)
                    || soa_groups.iter().any(|g| g.name == gname)
                {
                    return Err(format!("`{symbol}`: `# soa:` group name `{gname}` is invalid or duplicated"));
                }
                let fields: Vec<String> = inner.split(',').map(str::trim).filter(|f| !f.is_empty()).map(str::to_string).collect();
                if fields.is_empty() {
                    return Err(format!("`{symbol}`: `# soa:` group `{gname}` has no fields"));
                }
                for (fi, f) in fields.iter().enumerate() {
                    if !identifier(f) || NOT_RAW.contains(&f.as_str()) || fields[..fi].iter().any(|earlier| earlier == f) {
                        return Err(format!("`{symbol}`: `# soa:` group `{gname}` field `{f}` is invalid or duplicated"));
                    }
                }
                let expected: Vec<String> = fields.iter().map(|f| format!("{gname}_{f}")).collect();
                let start = (0..=named.len().saturating_sub(expected.len()))
                    .find(|&s| expected.iter().enumerate().all(|(k, exp)| named[s + k].0 == *exp))
                    .ok_or_else(|| format!("`{symbol}`: `# soa:` group `{gname}` does not match contiguous parameters"))?;
                for occ in &mut occupied[start..start + expected.len()] {
                    if *occ {
                        return Err(format!("`{symbol}`: `# soa:` group `{gname}` overlaps another group"));
                    }
                    *occ = true;
                }
                soa_groups.push(SoaGroup { name: gname.to_string(), start, fields });
            }
            soa_groups.sort_by_key(|g| g.start);
        }
        // Recover the same flattened ABI the compiler passes to SysvStack.
        // The shim and total in the header are claims, never inputs to selection.
        use crate::owned_image::{StackArrays, SysvStack};
        let mut parameters = Vec::new();
        let mut narrow = Vec::new();
        for (_, param) in &named {
            match param {
                OwnedParam::Word(w) | OwnedParam::WordMut(w) => {
                    if w.bytes() < 8 { narrow.push((parameters.len(), w.bytes())); }
                    parameters.push(false);
                }
                OwnedParam::Record { .. } => parameters.push(true),
                OwnedParam::Seq { .. } | OwnedParam::SeqRecord { .. } => parameters.extend([true, false]),
            }
        }
        let mut arrays = StackArrays::default();
        let scratch = field("# stack arrays: ")?;
        if let Some(line) = scratch {
            let bad = || missing("valid stack arrays");
            let (list, _) = line.split_once(" (").ok_or_else(bad)?;
            for array in list.split(", ") {
                let (ty, count) = array.strip_prefix('[').and_then(|a| a.strip_suffix(']'))
                    .and_then(|a| a.split_once("; ")).ok_or_else(bad)?;
                arrays.0.push((word_bytes(ty).ok_or_else(bad)?, count.parse().map_err(|_| bad())?));
                parameters.extend([true, false]);
            }
        }
        let line = field("# stack: ")?.ok_or_else(|| missing("stack"))?;
        let bad = || format!("`{symbol}`: inconsistent stack bound for the declared System V signature");
        let (_, rest) = line.split_once(" and the entry's room ").ok_or_else(bad)?;
        let (room, rest) = rest.split_once("); the floor ").ok_or_else(bad)?;
        let (budget, guard) = rest.split_once(" bytes below the stack pointer; guarded calls: ").ok_or_else(bad)?;
        let outputs = vec![false; results.len() + mut_word_count];
        let stack = SysvStack::select(&parameters, &outputs, &arrays, &narrow, guard != "none",
            budget.parse().map_err(|_| bad())?, room.parse().map_err(|_| bad())?).ok_or_else(bad)?;
        if stack.line() != format!("stack: {line}") || scratch.is_some_and(|s| arrays.header() != format!("stack arrays: {s}")) {
            return Err(bad());
        }
        let closed = match field("# precondition: ")? {
            Some(line) if line.starts_with("closed (") => true,
            Some(line) if line.starts_with("open: ") || line.starts_with("open ") => false,
            _ => return Err(missing("precondition")),
        };
        Ok(OwnedSignature { params: named, results, soa_groups, stack, closed })
    }
}

/// A row of `OWNED.tsv`: the module, the `owned fn` in it, and the symbol
/// it is exported under.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OwnedExport {
    pub module: String,
    pub function: String,
    pub symbol: String,
}

/// The modules `heather compile-owned` loads besides an export's own to
/// compile it and check its certificate (`IMPORTS`, `CERT_IMPORTS`,
/// `REFUSAL_IMPORTS` of `crates/cli/src/owned.rs`, which reads them from
/// here): a change to any of their closures is a change to the export, so
/// `scripts/linked` keys its memo on them (`--owned-rows`).
pub const OWNED_IMPORTS: &[&str] = &["bool", "nat", "option", "list", "bitvec", "shape", "owned", "place_why", "place_diag", "placement", "bytes_memory", "bytes_level",
    "bytes_level_routines", "bytes_level_incoming_entry", "bytes_level_scope", "bytes_level_scope_staged", "bytes_level_plan", "bytes_level_direct", "bytes_level_shared_plan", "bytes_level_start", "bytes_level_lower", "bytes_level_staged", "bytes_level_frame", "bytes_level_agree", "bytes_level_replay", "bytes_level_search", "owned_plans", "function_ir", "function_ir_operation", "function_ir_lower", "function_ir_lower_calls",
    "function_ir_lower_structured", "x86_64_asm", "x86_64_asm_runs", "x86_64_asm_table", "x86_64_fetch",
    "x86_64_data_read", "x86_64_stack", "x86_64_memory_contract", "x86_64_call_contract", "owned_probe"];
pub const OWNED_CERT_IMPORTS: &[&str] = &["logic", "pair", "span_set", "store", "atom", "steps", "body", "level2", "run", "verdict", "checker",
    "x86_64", "linux_world", "placement_seam", "placement_top", "placement_sound", "spec_world", "owned_spec", "spec_closed", "owned_optimized",
    "owned_pin_entry"];
pub const OWNED_SYSV_IMPORTS: &[&str] = &["bytes_level_placed", "bytes_level_placed_staged", "x86_64_sysv", "bytes_level_sysv", "bytes_level_sysv_many", "bytes_level_sysv_sret", "bytes_level_sysv_wide",
    "bytes_level_sysv_many_frame", "bytes_level_sysv_aligned", "bytes_level_sysv_array_stack_frame", "bytes_level_sysv_guard_array_frame",
    "bytes_level_sysv_guard", "bytes_level_sysv_array", "bytes_level_sysv_array_frame", "bytes_level_sysv_view", "owned_sysv", "owned_pin_sysv", "owned_pin_framed", "owned_pin_guard", "owned_pin_array", "owned_pin_view",
    "bytes_level_sysv_guard_wide", "owned_pin_guard_wide", "bytes_level_sysv_array_stack", "owned_pin_array_stack",
    "bytes_level_sysv_guard_array", "owned_pin_guard_array", "bytes_level_sysv_array_wide", "owned_pin_array_wide"];
pub const OWNED_REFUSAL_IMPORTS: &[&str] = &["utf8", "function_ir_refusal", "bytes_level_refusal"];

/// The rows of `OWNED.tsv`: `<module>\t<function>`, the function an `owned
/// fn`'s name, or `<symbol> = <name>`. Its parameters are not written: the
/// `.s` file states them, from the source's own signature. A symbol is
/// refused twice, or where `EXPORTS.tsv` (`runtime`) has it.
pub fn owned_exports(table: &str, runtime: &str) -> Result<Vec<OwnedExport>, String> {
    let runtime = exports(runtime)?;
    let mut rows: Vec<OwnedExport> = Vec::new();
    for line in table.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
        let (Some((module, function)), false) = (line.split_once('\t'), line.matches('\t').count() > 1) else {
            return Err(format!("OWNED.tsv: `{line}` is not `<module>\\t<function>`"));
        };
        let (symbol, function) = match function.split_once('=') {
            Some((symbol, name)) => (symbol.trim(), name.trim()),
            None => (function, function),
        };
        if !identifier(symbol) || !identifier(function) {
            return Err(format!("OWNED.tsv: `{line}`: the function is an `owned fn`'s name, and a symbol written before it as `<symbol> = <name>` is an ASCII identifier"));
        }
        if let Some(other) = rows.iter().find(|row| row.symbol == symbol) {
            return Err(format!("OWNED.tsv: `{function}` of `{module}` and `{}` of `{}` are both exported as `{symbol}`: write another symbol \
                before one of them, as `<symbol> = {function}`", other.function, other.module));
        }
        if let Some(other) = runtime.iter().find(|row| row.symbol == symbol) {
            return Err(format!("OWNED.tsv: `{function}` of `{module}` is exported as `{symbol}`, which EXPORTS.tsv exports `{}` of `{}` as: \
                write another symbol before it, as `<symbol> = {function}`", other.function, other.module));
        }
        rows.push(OwnedExport { module: module.to_string(), function: function.to_string(), symbol: symbol.to_string() });
    }
    Ok(rows)
}

/// `generated/owned.rs`: every row of `OWNED.tsv` linked, its code
/// declared over pointers and lengths, and a safe wrapper over Rust's
/// slices, from the signature its `.s` file states
/// (`assembly(symbol)`). Require a checked public adapter, even if the
/// program itself has a closed precondition. A guarded call is refused as it
/// exits the process when the stack's room is spent, which no Rust
/// caller can recover from.
pub fn owned_rs(table: &str, runtime: &str, assembly: &dyn Fn(&str) -> Result<String, String>) -> Result<String, String> {
    let rows = owned_exports(table, runtime)?;
    let mut links = String::new();
    let mut raw = String::new();
    let mut wrappers = String::new();
    for row in &rows {
        let symbol = &row.symbol;
        let text = assembly(symbol)?;
        let signature = OwnedSignature::read(&text, symbol)?;
        if signature.stack.guarded {
            return Err(format!("`{symbol}` (`{}` of `{}`) has a guarded call, which exits the process when the stack's room is spent: \
                crates/linked links no `owned fn` that can exit its caller", row.function, row.module));
        }
        // scripts/linked gives this symbol its own certificate. The native
        // gate rechecks the theorem and the emitted assembly independently.
        if !crate::owned_image::states_certified_entry(&text, symbol, signature.stack.frame) {
            return Err(format!("`{symbol}` has no certified System V entry in `{symbol}.s`: crates/linked needs the public adapter checked"));
        }
        links.push_str(&format!("linked!(\"{symbol}.s\");\n"));
        let word = |bytes: u8| format!("u{}", bytes as u32 * 8);
        let rust_name = |name: &str| if KEYWORDS.contains(&name) { format!("r#{name}") } else { name.to_string() };
        let (mut declared, mut taken, mut passed, mut lent, mut written, mut records, mut mut_word_outs) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut record_defs = String::new();
        for (raw_name, param) in &signature.params {
            let name = rust_name(raw_name);
            match param {
                OwnedParam::Word(abi) => {
                    declared.push(format!("{name}: {}", word(abi.bytes())));
                    taken.push(format!("{name}: {}", abi.param_ty()));
                    passed.push(abi.encode_arg(&name));
                }
                OwnedParam::WordMut(abi) => {
                    declared.push(format!("{name}: {}", word(abi.bytes())));
                    taken.push(format!("{name}: &mut {}", abi.param_ty()));
                    passed.push(abi.encode_arg(&format!("*{name}")));
                    mut_word_outs.push((name.clone(), *abi));
                }
                OwnedParam::Seq { elem, write } => {
                    let (pointer, borrow, parts) = if *write { ("*mut", "&mut ", "as_mut_ptr") } else { ("*const", "&", "as_ptr") };
                    declared.push(format!("{name}: {pointer} {}", word(elem.bytes())));
                    declared.push(format!("{}_len: u64", name.trim_start_matches("r#")));
                    taken.push(format!("{name}: {borrow}[{}]", elem.seq_elem_ty()));
                    let ptr_expr = match elem {
                        WordAbi::Unsigned(_) | WordAbi::OptionNiche { .. } => format!("{name}.{parts}()"),
                        WordAbi::Signed(b) => format!("{name}.{parts}() as {pointer} {}", word(*b)),
                    };
                    passed.push(ptr_expr);
                    passed.push(format!("{name}.len() as u64"));
                    lent.push(format!("`{name}`"));
                    if *write { written.push(format!("`{name}`")); }
                }
                OwnedParam::SeqRecord { fields, write } => {
                    let struct_name = format!("{symbol}_{raw_name}_elem");
                    let aligned = slice_record_naturally_aligned(fields);
                    let repr_attr = if aligned { "#[repr(C)]" } else { "#[repr(C, packed)]" };
                    let derive_attr = if aligned {
                        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]"
                    } else {
                        "#[derive(Clone, Copy, Default)]"
                    };
                    record_defs.push_str(&format!("\n/// Packed record element of slice argument `{raw_name}` of `{symbol}` (`placement`'s tightly-packed `LSeq(LRecord)` layout).\n\
                        #[allow(non_camel_case_types)]\n{repr_attr}\n{derive_attr}\npub struct {struct_name} {{\n"));
                    for (fi, &f) in fields.iter().enumerate() {
                        record_defs.push_str(&format!("    pub f{fi}: {},\n", f.seq_elem_ty()));
                    }
                    record_defs.push_str("}\n");
                    let (pointer, borrow, parts) = if *write { ("*mut", "&mut ", "as_mut_ptr") } else { ("*const", "&", "as_ptr") };
                    declared.push(format!("{name}: {pointer} u8"));
                    declared.push(format!("{}_len: u64", name.trim_start_matches("r#")));
                    taken.push(format!("{name}: {borrow}[{struct_name}]"));
                    passed.push(format!("{name}.{parts}().cast::<u8>()"));
                    passed.push(format!("{name}.len() as u64"));
                    lent.push(format!("`{name}`"));
                    if *write { written.push(format!("`{name}`")); }
                }
                OwnedParam::Record { fields, write } => {
                    let struct_name = format!("{symbol}_{raw_name}");
                    let aligned = record_naturally_aligned(fields);
                    let repr_attr = if aligned { "#[repr(C)]" } else { "#[repr(C, packed)]" };
                    let derive_attr = if aligned {
                        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]"
                    } else {
                        "#[derive(Clone, Copy, Default)]"
                    };
                    record_defs.push_str(&format!("\n/// Packed record argument `{raw_name}` of `{symbol}` (`placement`'s tightly-packed `LRecord` layout).\n\
                        #[allow(non_camel_case_types)]\n{repr_attr}\n{derive_attr}\npub struct {struct_name} {{\n"));
                    for (fi, &f) in fields.iter().enumerate() {
                        record_defs.push_str(&format!("    pub f{fi}: {},\n", f.seq_elem_ty()));
                    }
                    record_defs.push_str("}\n");
                    let (pointer, borrow) = if *write { ("*mut", "&mut ") } else { ("*const", "&") };
                    declared.push(format!("{name}: {pointer} u8"));
                    taken.push(format!("{name}: {borrow}{struct_name}"));
                    passed.push(format!("({name} as {pointer} {struct_name}).cast::<u8>()"));
                    records.push(format!("`{name}`"));
                    if *write { written.push(format!("`{name}`")); }
                }
            }
        }
        let raw_outs: Vec<WordAbi> = signature.results.iter().copied().chain(mut_word_outs.iter().map(|(_, abi)| *abi)).collect();
        let (answer, call) = if mut_word_outs.is_empty() {
            match signature.results[..] {
                [] => (String::new(), format!("unsafe {{ raw::{symbol}({}) }}", passed.join(", "))),
                [r0] => {
                    let raw_call = format!("unsafe {{ raw::{symbol}({}) }}", passed.join(", "));
                    let body = match r0 {
                        WordAbi::Unsigned(_) => raw_call,
                        _ => r0.decode_result(&raw_call, false),
                    };
                    (format!(" -> {}", r0.result_ty()), body)
                }
                [first, second] => (
                    format!(" -> ({}, {})", first.result_ty(), second.result_ty()),
                    format!("let answer = unsafe {{ raw::{symbol}({}) }};\n    \
                        // A narrow answer comes back zero above its width: the cast\n    // keeps every bit.\n    ({}, {})",
                        passed.join(", "), first.decode_result("answer.first", true), second.decode_result("answer.second", true)),
                ),
                ref many => {
                    let tys = many.iter().map(|r| r.result_ty()).collect::<Vec<_>>().join(", ");
                    let decoded = many.iter().enumerate()
                        .map(|(i, r)| r.decode_result(&format!("answer.w{i}"), true))
                        .collect::<Vec<_>>()
                        .join(", ");
                    (
                        format!(" -> ({tys})"),
                        format!("let answer = unsafe {{ raw::{symbol}({}) }};\n    \
                            // A narrow answer comes back zero above its width: the cast\n    // keeps every bit.\n    ({decoded})",
                            passed.join(", ")),
                    )
                }
            }
        } else {
            let field_at = |i: usize| -> (String, bool) {
                match raw_outs.len() {
                    1 => ("answer".to_string(), false),
                    2 => (if i == 0 { "answer.first".to_string() } else { "answer.second".to_string() }, true),
                    _ => (format!("answer.w{i}"), true),
                }
            };
            let mut body = format!("let answer = unsafe {{ raw::{symbol}({}) }};", passed.join(", "));
            let base = signature.results.len();
            for (k, (mname, mabi)) in mut_word_outs.iter().enumerate() {
                let (expr, narrow) = field_at(base + k);
                body.push_str(&format!("\n    *{mname} = {};", mabi.decode_param(&expr, narrow)));
            }
            let ret_ty = match signature.results[..] {
                [] => String::new(),
                [r0] => {
                    let (expr, narrow) = field_at(0);
                    body.push_str(&format!("\n    {}", r0.decode_result(&expr, narrow)));
                    format!(" -> {}", r0.result_ty())
                }
                ref many => {
                    let tys = many.iter().map(|r| r.result_ty()).collect::<Vec<_>>().join(", ");
                    let decoded = many.iter().enumerate()
                        .map(|(i, r)| { let (expr, narrow) = field_at(i); r.decode_result(&expr, narrow) })
                        .collect::<Vec<_>>()
                        .join(", ");
                    body.push_str(&format!("\n    ({decoded})"));
                    format!(" -> ({tys})")
                }
            };
            (ret_ty, body)
        };
        let raw_answer = match raw_outs[..] {
            [] => String::new(),
            [r0] => format!(" -> {}", word(r0.bytes())),
            [_, _] => {
                raw.push_str(&format!("    /// `{symbol}`'s two answer words, in RAX and RDX as System V returns a\n    /// structure of two words.\n    \
                    #[allow(non_camel_case_types)]\n    #[repr(C)]\n    pub struct {symbol}_answer {{\n        pub first: u64,\n        pub second: u64,\n    }}\n"));
                format!(" -> {symbol}_answer")
            }
            ref many => {
                raw.push_str(&format!("    /// `{symbol}`'s {} answer words, returned via System V `sret`.\n    \
                    #[allow(non_camel_case_types)]\n    #[repr(C)]\n    pub struct {symbol}_answer {{\n", many.len()));
                for i in 0..many.len() {
                    raw.push_str(&format!("        pub w{i}: u64,\n"));
                }
                raw.push_str("    }\n");
                format!(" -> {symbol}_answer")
            }
        };
        raw.push_str(&format!("    unsafe extern \"sysv64\" {{\n        pub unsafe fn {symbol}({}){raw_answer};\n    }}\n", declared.join(", ")));
        let doc = format!("/// `owned fn {}` of `{}`. STACK: {} bytes.", row.function, row.module, signature.stack.total);
        // The precondition: proved at every argument list a caller's words
        // and slices make (`closed`), or the caller's to meet, and the
        // wrapper `unsafe`.
        let (doc, unsafety, precondition) = if signature.closed {
            (doc, "", "
    // - the arguments meet the precondition (`spec_pres`): the certificate's
    //   `_pres_total` (`SpecTotal`, spec_closed.hthr) proves it at every
    //   argument list coded at the signature whose sequences' lengths fit a
    //   word, which Rust's words and slices are.")
        } else {
            (format!("{doc}
///
/// # Safety
///
/// The arguments meet the program's precondition (`spec_pres`): its loops
/// end at them and what the ownership check owes holds along its meaning.
/// The certificate does not state it in closed form (the source has no
/// `{}_pres_total`).", row.function), "unsafe ", "
    // - the arguments meet the precondition (`spec_pres`): this function's
    //   `# Safety`, the caller's to meet.")
        };
        let lending = if lent.is_empty() { String::new() } else { format!("
    // - each sequence is its first element's address and its element count
    //   (`values_lower`): a slice's pointer and `len()`, for {}; the
    //   elements are live, initialised memory for the whole call
    //   (`Lendable::live`, `HeapInjects`), and an empty one is read nowhere.", lent.join(", ")) };
        let rec_lending = if records.is_empty() { String::new() } else { format!("
    // - each record ({}) is passed as a pointer to its generated `#[repr(C)]`
    //   (or `#[repr(C, packed)]`) struct, matching `placement`'s tightly-packed
    //   `LRecord` field offsets.", records.join(", ")) };
        let writing = if written.is_empty() { String::new() } else { format!("
    // - a sequence the function may change is apart from every other
    //   argument and writable (`Lendable::apart`, `WritesLent`): {} is a
    //   `&mut` borrow, which nothing else holds for the call. Sequences lent
    //   to read may share memory, as `Lendable` lets them.", written.join(", ")) };
        wrappers.push_str(&record_defs);
        wrappers.push_str(&format!("
{doc}
pub {unsafety}fn {symbol}({taken}){answer} {{
    // SAFETY (`_sysv_entry` covers the public adapter and `_end_to_end`
    // covers the program it calls):
    // - the declaration passes these words in System V order. The checked
    //   adapter prepares the private entry and preserves the caller's
    //   callee-saved registers.{lending}{rec_lending}{writing}{precondition}
    // - the stack below this call's return address has STACK bytes of room;
    //   the program has no guarded call (refused here otherwise), so it never
    //   exits the process. The room is the platform's to give.
    {call}
}}
", taken = taken.join(", ")));
        if !signature.soa_groups.is_empty() {
            let mut view_taken = Vec::new();
            let mut view_passed = Vec::new();
            for group in &signature.soa_groups {
                let view_struct = format!("{symbol}_{}", group.name);
                let members = &signature.params[group.start..group.start + group.fields.len()];
                let has_lt = members.iter().any(|(_, p)| matches!(p, OwnedParam::Seq { .. } | OwnedParam::SeqRecord { .. }));
                let all_debug = members.iter().all(|(_, p)| match p {
                    OwnedParam::Record { fields, .. } => record_naturally_aligned(fields),
                    OwnedParam::SeqRecord { fields, .. } => slice_record_naturally_aligned(fields),
                    _ => true,
                });
                let lt = if has_lt { "<'a>" } else { "" };
                let derive_line = if all_debug { "#[derive(Debug)]\n" } else { "" };
                wrappers.push_str(&format!(
                    "\n/// Zero-cost SoA view struct for flattened parameter `{}` of `{symbol}`.\n\
                     #[allow(non_camel_case_types)]\n{derive_line}pub struct {view_struct}{lt} {{\n",
                    group.name
                ));
                for (field, (raw_name, param)) in group.fields.iter().zip(members.iter()) {
                    let fname = rust_name(field);
                    let fty = match param {
                        OwnedParam::Word(abi) | OwnedParam::WordMut(abi) => abi.param_ty(),
                        OwnedParam::Seq { elem, write: false } => format!("&'a [{}]", elem.seq_elem_ty()),
                        OwnedParam::Seq { elem, write: true } => format!("&'a mut [{}]", elem.seq_elem_ty()),
                        OwnedParam::SeqRecord { write: false, .. } => format!("&'a [{symbol}_{raw_name}_elem]"),
                        OwnedParam::SeqRecord { write: true, .. } => format!("&'a mut [{symbol}_{raw_name}_elem]"),
                        OwnedParam::Record { .. } => format!("{symbol}_{raw_name}"),
                    };
                    wrappers.push_str(&format!("    pub {fname}: {fty},\n"));
                }
                wrappers.push_str("}\n");
            }
            let mut i = 0usize;
            while i < signature.params.len() {
                if let Some(group) = signature.soa_groups.iter().find(|g| g.start == i) {
                    let members = &signature.params[group.start..group.start + group.fields.len()];
                    let has_lt = members.iter().any(|(_, p)| matches!(p, OwnedParam::Seq { .. } | OwnedParam::SeqRecord { .. }));
                    let any_write = members.iter().any(|(_, p)| match p {
                        OwnedParam::WordMut(_) => true,
                        OwnedParam::Seq { write, .. } | OwnedParam::SeqRecord { write, .. } | OwnedParam::Record { write, .. } => *write,
                        OwnedParam::Word(_) => false,
                    });
                    let gname = rust_name(&group.name);
                    let borrow = if any_write { "&mut " } else { "&" };
                    let lt = if has_lt { "<'_>" } else { "" };
                    view_taken.push(format!("{gname}: {borrow}{symbol}_{}{lt}", group.name));
                    for (field, (_, param)) in group.fields.iter().zip(members.iter()) {
                        let fname = rust_name(field);
                        let expr = match param {
                            OwnedParam::Word(_) | OwnedParam::Seq { .. } | OwnedParam::SeqRecord { .. } => format!("{gname}.{fname}"),
                            OwnedParam::WordMut(_) => format!("&mut {gname}.{fname}"),
                            OwnedParam::Record { write: false, .. } => format!("&{gname}.{fname}"),
                            OwnedParam::Record { write: true, .. } => format!("&mut {gname}.{fname}"),
                        };
                        view_passed.push(expr);
                    }
                    i += group.fields.len();
                } else {
                    view_taken.push(taken[i].clone());
                    view_passed.push(rust_name(&signature.params[i].0));
                    i += 1;
                }
            }
            let view_call = if signature.closed {
                format!("{symbol}({})", view_passed.join(", "))
            } else {
                format!("unsafe {{ {symbol}({}) }}", view_passed.join(", "))
            };
            let view_doc = if signature.closed {
                format!("/// Ergonomic zero-cost SoA view wrapper for [`{symbol}`].")
            } else {
                format!("/// Ergonomic zero-cost SoA view wrapper for [`{symbol}`].\n///\n/// # Safety\n///\n/// Same preconditions as [`{symbol}`].")
            };
            wrappers.push_str(&format!(
                "\n{view_doc}\n#[inline]\npub {unsafety}fn {symbol}_view({view_taken}){answer} {{\n    {view_call}\n}}\n",
                view_taken = view_taken.join(", "),
            ));
        }
    }
    let mut text = String::from("// Generated by `scripts/linked` from `OWNED.tsv` and the signature each
// assembly file states. Not edited: `crates/cli/tests/linked_exports.rs`
// holds this file to its generator (`heather_cli::linked::owned_rs`).
//
// Each assembly file comes from `heather native owned --asm`. Its
// certificate covers the program and the public System V adapter
// (docs/native/owned-native-cli.md §2). This module and `exports.rs`
// are the only exceptions to the crate's ban on unsafe code.

// Each file is the compiler's output, verbatim (`options(raw)`). It switches
// to Intel syntax itself and back to AT&T at its end (so the lint that
// prefers `options(att_syntax)` is allowed: the file is read by assemblers
// outside Rust too), and ends in a `.note.GNU-stack` section, so it is
// bracketed to leave the section where it was.
#![allow(bad_asm_style)]
macro_rules! linked {
    ($file:literal) => {
        core::arch::global_asm!(
            \".pushsection .text\",
            include_str!($file),
            \".popsection\",
            options(raw)
        );
    };
}
");
    text.push_str(&links);
    if !raw.is_empty() {
        text.push_str(&format!("
// Each function as its code takes it: a sequence its address and its element
// count. `unsafe`, because the certificate holds only where those are a
// live sequence, apart from the others where it is written; the wrappers
// below are where that is so.
mod raw {{
{raw}}}
{wrappers}"));
    }
    Ok(text)
}

/// `generated/constants.rs`: each row of `CONSTANTS.tsv` (`<module>\t<def>`)
/// a `pub const` whose value is the module's own: the `def` of that name,
/// read from `module(path)`'s source, which must be `def <name>: Nat =
/// <numeral>;`. A value the Rust that reads the linked code's answers must
/// agree on with that code (`TOKEN_END_BITS`, where a token word's kind
/// starts) is then written once, in Heather, and the code uses the `def`;
/// a `def` that is anything but a numeral is refused here, not evaluated.
/// Read as Rust's shift counts are, a `u32`.
pub fn constants_rs(table: &str, module: &dyn Fn(&str) -> Result<String, String>) -> Result<String, String> {
    let mut text = String::from("// Generated by `scripts/linked` from `CONSTANTS.tsv` and the `def` each row
// names. Not edited: `crates/cli/tests/linked_exports.rs` holds this file to
// its generator (`heather_cli::linked::constants_rs`).
");
    let mut named: Vec<&str> = Vec::new();
    for line in table.lines().filter(|line| !line.starts_with('#') && !line.trim().is_empty()) {
        let (Some((path, name)), false) = (line.split_once('\t'), line.matches('\t').count() > 1) else {
            return Err(format!("CONSTANTS.tsv: `{line}` is not `<module>\\t<def>`"));
        };
        if named.contains(&name) { return Err(format!("CONSTANTS.tsv lists `{name}` twice")); }
        named.push(name);
        let source = module(path)?;
        let file = heather_syntax::parse_file(&source).map_err(|e| format!("{path}: does not parse: {e:?}"))?;
        let not_a_numeral = || format!("CONSTANTS.tsv: `{name}` of `{path}` is not `def {name}: Nat = <numeral>;`");
        let decl = file.items.iter().find_map(|item| match item {
            heather_syntax::ast::Item::Decl(decl) if decl.value && decl.name == name => Some(decl),
            _ => None,
        }).ok_or_else(|| format!("CONSTANTS.tsv: `{path}` defines no `def {name}`"))?;
        let value = match (&decl.result.kind, decl.body.stmts.is_empty(), &decl.body.result.kind) {
            (heather_syntax::ast::TyKind::Nat, true, heather_syntax::ast::ExprKind::Num(value)) => value,
            _ => return Err(not_a_numeral()),
        };
        let value = value.as_u64().filter(|value| *value <= u64::from(u32::MAX))
            .ok_or_else(|| format!("CONSTANTS.tsv: `{name}` of `{path}` is past a `u32`"))?;
        text.push_str(&format!("\n/// `{name}` of `{path}`.\npub const {name}: u32 = {value};\n"));
    }
    Ok(text)
}

/// The module that holds the token kinds' table, `TOKEN_KINDS`, from the
/// repository's root.
pub const KINDS_TABLE: &str = "lib/lang/lexer/lexer_kinds.hthr";
/// The module whose `KIND_*` constants number the token kinds.
pub const KINDS_NUMBERED: &str = "lib/lang/lexer/lexer_scan.hthr";

/// A row of `TOKEN_KINDS`: the `KIND_*` it names, its code, its name as the
/// Rust lexer's `TokKind` spells it, and its spellings.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TokenKind {
    pub constant: String,
    pub code: u64,
    pub name: String,
    pub spellings: Vec<String>,
}

/// The rows of `TOKEN_KINDS` in [`KINDS_TABLE`], each code its `KIND_*` of
/// [`KINDS_NUMBERED`], read from the sources as written (as
/// [`constants_rs`] reads a `def`: nothing is evaluated, and a row that is
/// not `TokenKind(KIND_<name>, "<Name>", ["<spelling>", …])` is refused).
/// Refused too, so the table is the one numbering: a `KIND_*` no row
/// names, two rows of one `KIND_*` or one spelling, a code that is not the
/// row's position (from 1), and a name that is not its constant's (`LtEq`
/// for `KIND_LT_EQ`: the same letters, case and `_` aside).
pub fn token_kinds(module: &dyn Fn(&str) -> Result<String, String>) -> Result<Vec<TokenKind>, String> {
    use heather_syntax::ast::{ExprKind, Item};
    let parse = |path: &str| -> Result<heather_syntax::ast::File, String> {
        heather_syntax::parse_file(&module(path)?).map_err(|e| format!("{path}: does not parse: {e:?}"))
    };
    let numbered = parse(KINDS_NUMBERED)?;
    let mut codes: Vec<(String, u64)> = Vec::new();
    for item in &numbered.items {
        let Item::Decl(decl) = item else { continue };
        if !decl.value || !decl.name.starts_with("KIND_") { continue }
        let code = match (decl.body.stmts.is_empty(), &decl.body.result.kind) {
            (true, ExprKind::Num(value)) => value.as_u64(),
            _ => None,
        }.ok_or_else(|| format!("{KINDS_NUMBERED}: `{}` is not `def {}: u64 = <numeral>;`", decl.name, decl.name))?;
        codes.push((decl.name.clone(), code));
    }
    let table = parse(KINDS_TABLE)?;
    let rows = table.items.iter().find_map(|item| match item {
        Item::Decl(decl) if decl.value && decl.name == "TOKEN_KINDS" && decl.body.stmts.is_empty() => match &decl.body.result.kind {
            ExprKind::CollectionLit(rows) => Some(rows),
            _ => None,
        },
        _ => None,
    }).ok_or_else(|| format!("{KINDS_TABLE}: no `def TOKEN_KINDS: List<TokenKind> = [ … ];`"))?;
    let mut kinds: Vec<TokenKind> = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        let position = index as u64 + 1;
        let not_a_row = || format!("{KINDS_TABLE}: row {position} of `TOKEN_KINDS` is not `TokenKind(KIND_<name>, \"<Name>\", [\"<spelling>\", …])`");
        let ExprKind::App { head, args, named, .. } = &row.kind else { return Err(not_a_row()) };
        let (ExprKind::Var(head), [constant, name, spellings], true) = (&head.kind, args.as_slice(), named.is_empty()) else { return Err(not_a_row()) };
        let (true, ExprKind::Var(constant), ExprKind::Str(name), ExprKind::CollectionLit(spellings)) = (head == "TokenKind", &constant.kind, &name.kind, &spellings.kind) else {
            return Err(not_a_row());
        };
        let spellings = spellings.iter().map(|spelling| match &spelling.kind {
            ExprKind::Str(text) if !text.is_empty() => Ok(text.clone()),
            _ => Err(not_a_row()),
        }).collect::<Result<Vec<_>, _>>()?;
        let code = codes.iter().find(|(named, _)| named == constant).map(|(_, code)| *code)
            .ok_or_else(|| format!("{KINDS_TABLE}: row {position} names `{constant}`, which {KINDS_NUMBERED} does not define"))?;
        if code != position {
            return Err(format!("{KINDS_TABLE}: row {position} is `{constant}` = {code}; the rows are in code order, from 1"));
        }
        let letters = |text: &str| text.replace('_', "").to_uppercase();
        if constant.strip_prefix("KIND_").map(letters) != Some(letters(name)) || !identifier(name) {
            return Err(format!("{KINDS_TABLE}: row {position} names `{constant}` `{name}`; a row's name is its constant's letters"));
        }
        for spelling in &spellings {
            if let Some(other) = kinds.iter().find(|kind| kind.spellings.contains(spelling)) {
                return Err(format!("{KINDS_TABLE}: `{spelling}` spells both `{}` and `{name}`", other.name));
            }
        }
        kinds.push(TokenKind { constant: constant.clone(), code, name: name.clone(), spellings });
    }
    if let Some((constant, code)) = codes.iter().find(|(constant, _)| !kinds.iter().any(|kind| &kind.constant == constant)) {
        return Err(format!("{KINDS_TABLE}: `{constant}` = {code} of {KINDS_NUMBERED} has no row in `TOKEN_KINDS`"));
    }
    Ok(kinds)
}

/// `generated/kinds.rs`: the token kinds of [`token_kinds`] as a Rust
/// `enum Kind`, its discriminants the codes, with every kind in code order
/// and each kind's spellings. The linked scanner's `Kind` is this file, and
/// so is the Rust lexer's `ScanKind` (`heather_syntax::lexer::scan_code`),
/// so neither crate numbers a kind by hand.
pub fn kinds_rs(module: &dyn Fn(&str) -> Result<String, String>) -> Result<String, String> {
    let kinds = token_kinds(module)?;
    let mut text = format!("// Generated by `scripts/linked` from `TOKEN_KINDS` of `{KINDS_TABLE}`
// and the `KIND_*` constants of `{KINDS_NUMBERED}`. Not edited:
// `crates/cli/tests/linked_exports.rs` holds this file to its generator
// (`heather_cli::linked::kinds_rs`). Included by `heather-linked` as
// `scanner::Kind` and by `heather-syntax` as `lexer::ScanKind`.

/// A token's kind, numbered as the scanner accepts it: its `KIND_*`. A kind
/// with no spelling is a class (names, numerals, literals, holes,
/// whitespace, comments, the end of the source).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Kind {{
");
    let spelled = |kind: &TokenKind| kind.spellings.iter().map(|s| format!("{s:?}")).collect::<Vec<_>>().join(", ");
    for kind in &kinds {
        let shown = kind.spellings.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", ");
        let doc = if shown.is_empty() { format!("`{}`.", kind.constant) } else { format!("`{}`: {shown}.", kind.constant) };
        text.push_str(&format!("    /// {doc}\n    {} = {},\n", kind.name, kind.code));
    }
    text.push_str(&format!("}}

impl Kind {{
    /// Every kind, in code order: `ALL[k as usize - 1] == k`.
    pub const ALL: [Kind; {}] = [
", kinds.len()));
    for kind in &kinds {
        text.push_str(&format!("        Kind::{},\n", kind.name));
    }
    text.push_str("    ];

    /// The kind with this code, if it is one.
    pub const fn of_code(code: u64) -> Option<Kind> {
        if code == 0 || code > Kind::ALL.len() as u64 {
            return None;
        }
        Some(Kind::ALL[code as usize - 1])
    }

    /// The code the automaton accepts this kind with.
    pub const fn code(self) -> u64 {
        self as u64
    }

    /// The texts that are one token of this kind; none for a class.
    pub const fn spellings(self) -> &'static [&'static str] {
        match self {
");
    for kind in kinds.iter().filter(|kind| !kind.spellings.is_empty()) {
        text.push_str(&format!("            Kind::{} => &[{}],\n", kind.name, spelled(kind)));
    }
    text.push_str("            _ => &[],
        }
    }

    /// The longest spelling `text` starts with, as its kind and its length
    /// in bytes; `None` where it starts with none. A lexer cuts a fixed
    /// token by this, so a spelling is matched where the table has it and
    /// nowhere else. (`>>` is a shift only where a token may start one, which
    /// the bytes alone do not say: the caller decides that.)
    pub fn spelled_at(text: &[u8]) -> Option<(Kind, usize)> {
        match text.first()? {
");
    // Every spelling by its first byte, longest first, so the first that
    // matches is the longest.
    let mut by_first: std::collections::BTreeMap<u8, Vec<(&str, &TokenKind)>> = std::collections::BTreeMap::new();
    for kind in &kinds {
        for spelling in &kind.spellings {
            by_first.entry(spelling.as_bytes()[0]).or_default().push((spelling, kind));
        }
    }
    for (first, mut spellings) in by_first {
        spellings.sort_by(|a, b| b.0.len().cmp(&a.0.len()).then(a.0.cmp(b.0)));
        // A one-byte spelling is the first byte itself, so it is what is
        // left when no longer one matches.
        let alone = spellings.last().filter(|(spelling, _)| spelling.len() == 1).map(|(_, kind)| kind.name.clone());
        let longer: Vec<_> = spellings.iter().filter(|(spelling, _)| spelling.len() > 1).collect();
        text.push_str(&format!("            {first:#04x} => "));
        if longer.is_empty() {
            text.push_str(&format!("Some((Kind::{}, 1)),\n", alone.expect("a spelling")));
            continue;
        }
        text.push_str("{\n");
        for (index, (spelling, kind)) in longer.iter().enumerate() {
            let keyword = if index == 0 { "                if" } else { " else if" };
            text.push_str(&format!("{keyword} text.starts_with({spelling:?}.as_bytes()) {{\n                    Some((Kind::{}, {}))\n                }}", kind.name, spelling.len()));
        }
        let otherwise = alone.map(|name| format!("Some((Kind::{name}, 1))")).unwrap_or_else(|| "None".to_string());
        text.push_str(&format!(" else {{\n                    {otherwise}\n                }}\n            }}\n"));
    }
    text.push_str("            _ => None,
        }
    }
}

/// Calls `$then!` with the name of every kind that has a spelling: the
/// kinds a lexer's token type has as unit variants of the same names
/// (`heather_syntax::TokKind`), which it maps to and from [`Kind`] by these.
#[allow(unused_macros)]
macro_rules! spelled_kinds {
    ($then:ident) => {
        $then! {
");
    for kind in kinds.iter().filter(|kind| !kind.spellings.is_empty()) {
        text.push_str(&format!("            {}
", kind.name));
    }
    text.push_str("        }
    };
}
");
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    // A constant is the module's `def`, a numeral, and nothing else is
    // read as one.
    #[test]
    fn a_constant_is_its_definition() {
        let module = |path: &str| match path {
            "m.hthr" => Ok("import nat;\ndef BITS: Nat = 56;\ndef MORE: Nat = 4294967296;\ndef SUM: Nat = 50 + 6;\nfn F() → Nat { 3 }\n".to_string()),
            other => Err(format!("{other} was read")),
        };
        let text = constants_rs("# comment\nm.hthr\tBITS\n", &module).unwrap();
        assert!(text.contains("\n/// `BITS` of `m.hthr`.\npub const BITS: u32 = 56;\n"), "{text}");
        for (row, why) in [("m.hthr\tSUM\n", "is not `def SUM: Nat = <numeral>;`"), ("m.hthr\tF\n", "defines no `def F`"),
            ("m.hthr\tMORE\n", "past a `u32`"), ("m.hthr\tBITS\nm.hthr\tBITS\n", "twice"), ("m.hthr\n", "is not `<module>"),
            ("m.hthr\tBITS\tmore\n", "is not `<module>"), ("n.hthr\tBITS\n", "n.hthr was read")] {
            let refused = constants_rs(row, &module).unwrap_err();
            assert!(refused.contains(why), "{row}: {refused}");
        }
    }

    // The table is the one numbering: each refusal names what is wrong.
    #[test]
    fn a_token_kind_table_is_refused_where_it_is_not_one_numbering() {
        let numbered = "def KIND_IDENT: u64 = 1;\ndef KIND_LT_EQ: u64 = 2;\n";
        let table = |rows: &str| -> Result<Vec<TokenKind>, String> {
            let (numbered, rows) = (numbered.to_string(), format!("def TOKEN_KINDS: List<TokenKind> = [{rows}];\n"));
            token_kinds(&move |path: &str| Ok(if path == KINDS_NUMBERED { numbered.clone() } else { rows.clone() }))
        };
        let kinds = table(r#"TokenKind(KIND_IDENT, "Ident", []), TokenKind(KIND_LT_EQ, "LtEq", ["<=", "≤"])"#).unwrap();
        assert_eq!(kinds[1], TokenKind { constant: "KIND_LT_EQ".into(), code: 2, name: "LtEq".into(), spellings: vec!["<=".into(), "≤".into()] });
        for (rows, why) in [
            (r#"TokenKind(KIND_IDENT, "Ident", [])"#, "`KIND_LT_EQ` = 2 of lib/lang/lexer/lexer_scan.hthr has no row"),
            (r#"TokenKind(KIND_LT_EQ, "LtEq", []), TokenKind(KIND_IDENT, "Ident", [])"#, "row 1 is `KIND_LT_EQ` = 2"),
            (r#"TokenKind(KIND_IDENT, "Ident", []), TokenKind(KIND_LT_EQ, "Le", [])"#, "row 2 names `KIND_LT_EQ` `Le`"),
            (r#"TokenKind(KIND_IDENT, "Ident", ["<="]), TokenKind(KIND_LT_EQ, "LtEq", ["<="])"#, "`<=` spells both `Ident` and `LtEq`"),
            (r#"TokenKind(KIND_IDENT, "Ident", []), TokenKind(KIND_GT, "Gt", [])"#, "row 2 names `KIND_GT`, which"),
            (r#"TokenKind(KIND_IDENT, "Ident", []), TokenKind(KIND_LT_EQ, "LtEq", [""])"#, "row 2 of `TOKEN_KINDS` is not"),
        ] {
            let refused = table(rows).expect_err(rows);
            assert!(refused.contains(why), "{rows}: {refused}");
        }
    }

    fn stated(symbol: &str, kinds: &[Kind], stack: u64) -> String {
        format!("# a first line\n{}.text\n", header(symbol, &Signature { kinds: kinds.to_vec(), stack, results: 1 }))
    }

    // A file that exports several symbols states each one's signature, and
    // each is read as its own: by its whole name, with its own stack.
    #[test]
    fn each_symbol_of_a_file_reads_its_own() {
        let (root, entry, other) = (Signature { kinds: vec![Kind::Span, Kind::Word], stack: 360, results: 1 }, Signature { kinds: vec![Kind::Word, Kind::Word], stack: 144, results: 1 },
            Signature { kinds: vec![Kind::Word], stack: 72, results: 1 });
        let text = format!("# a first line\n{}{}{}.text\n", header("scan", &root), header("scan_step", &entry), header("step", &other));
        assert_eq!(Signature::read(&text, "scan"), Ok(root));
        assert_eq!(Signature::read(&text, "scan_step"), Ok(entry));
        assert_eq!(Signature::read(&text, "step"), Ok(other));
        assert!(Signature::read(&text, "scan_").unwrap_err().contains("states no signature of its own"));
        // A signature with no stack line after it is not this compiler's.
        let cut = format!("# signature: f(word) -> word\n{}", header("g", &Signature { kinds: vec![], stack: 72, results: 1 }));
        assert!(Signature::read(&cut, "f").unwrap_err().contains("states no stack"));
    }

    // An entry of another export's program is declared from that export's
    // file and links nothing of its own.
    #[test]
    fn an_entry_is_declared_from_its_program() {
        let manifest = "m.hthr\tstep\tstate, byte\tscan\nn.hthr\tscan\ttext: span, at\n";
        let assembly = |function: &str| match function {
            "scan" => Ok(format!("{}{}.text\n", header("scan", &Signature { kinds: vec![Kind::Span, Kind::Word], stack: 216, results: 1 }),
                header("step", &Signature { kinds: vec![Kind::Word, Kind::Word], stack: 72, results: 1 }))),
            other => Err(format!("{other}.s was read")),
        };
        let text = exports_rs(manifest, &assembly).unwrap();
        assert!(text.contains("linked!(\"scan.s\");\n") && !text.contains("linked!(\"step.s\")"), "{text}");
        assert!(text.contains("    /// `step` of `m.hthr`, a function of `scan`'s program. STACK: 72 bytes.\n    pub safe fn step(state: u64, byte: u64) -> u64;\n"), "{text}");
        assert!(text.contains("pub fn scan(text: &[u8], at: u64) -> u64 {"), "{text}");
        let rows = exports(manifest).unwrap();
        assert_eq!((rows[0].file(), rows[0].entry().as_str(), rows[1].file()), ("scan", "m::step", "scan"));
        // The entry is held to its own signature in that file.
        let refused = exports_rs("m.hthr\tstep\tstate\tscan\nn.hthr\tscan\ttext: span, at\n", &assembly).unwrap_err();
        assert!(refused.contains("declares `step(word)`, and its compiled code takes `(word, word)`"), "{refused}");
        for (table, why) in [("m.hthr\tstep\ta\tscan\n", "which is no row"),
            ("m.hthr\tstep\ta\tscan\nm.hthr\tscan\ta\tlast\nm.hthr\tlast\ta\n", "which is itself an entry of `last`"),
            ("m.hthr\tstep\ta\tscan\tmore\n", "is not `<module>"), ("m.hthr\tstep\ta\t9\n", "is not `<module>")] {
            let refused = exports_rs(table, &assembly).unwrap_err();
            assert!(refused.contains(why), "{table}: {refused}");
        }
    }

    #[test]
    fn a_header_reads_back() {
        for kinds in [&[][..], &[Kind::Word], &[Kind::Span, Kind::Word], &[Kind::Word, Kind::Span, Kind::Span], &[Kind::SpanMut, Kind::Span, Kind::Word]] {
            let signature = Signature { kinds: kinds.to_vec(), stack: 216, results: 1 };
            assert_eq!(Signature::read(&stated("f", kinds, 216), "f"), Ok(signature));
        }
        // Another function's file, or one from before the header, is refused.
        assert!(Signature::read(&stated("g", &[Kind::Word], 72), "f").is_err());
        assert!(Signature::read("# Heather certified program\n.text\n", "f").is_err());
    }

    #[test]
    fn a_declaration_follows_the_code() {
        let manifest = "# comment\nm.hthr\tf\ta, b\nm.hthr\tg\ttext: span, count\n";
        let assembly = |function: &str| Ok(match function {
            "f" => stated("f", &[Kind::Word, Kind::Word], 72),
            _ => stated("g", &[Kind::Span, Kind::Word], 144),
        });
        let text = exports_rs(manifest, &assembly).unwrap();
        assert!(text.contains("    /// `f` of `m.hthr`. STACK: 72 bytes.\n    pub safe fn f(a: u64, b: u64) -> u64;\n"), "{text}");
        assert!(text.contains("        pub unsafe fn g(text: *const u8, text_length: u64, count: u64) -> u64;\n"), "{text}");
        assert!(text.contains("pub fn g(text: &[u8], count: u64) -> u64 {"), "{text}");
        assert!(text.contains("unsafe { raw::g(text.as_ptr(), text.len() as u64, count) }"), "{text}");
    }

    // A span the code stores into is taken by `&mut`, and the wrapper says
    // what a lending to write asks.
    #[test]
    fn a_written_span_is_borrowed_to_write() {
        let assembly = |_: &str| Ok(stated("w", &[Kind::SpanMut, Kind::Span, Kind::Word], 144));
        let text = exports_rs("m.hthr\tw\tout: span mut, text: span, count\n", &assembly).unwrap();
        assert!(text.contains("        pub unsafe fn w(out: *mut u8, out_length: u64, text: *const u8, text_length: u64, count: u64) -> u64;\n"), "{text}");
        assert!(text.contains("pub fn w(out: &mut [u8], text: &[u8], count: u64) -> u64 {"), "{text}");
        assert!(text.contains("unsafe { raw::w(out.as_mut_ptr(), out.len() as u64, text.as_ptr(), text.len() as u64, count) }"), "{text}");
        assert!(text.contains("// - the bytes of `out` may be stored into"), "{text}");
        // A reader's wrapper says nothing of stores, and the table cannot
        // lend to read what the code writes, nor to write what it reads.
        let reader = exports_rs("m.hthr\tg\ttext: span, count\n", &|_: &str| Ok(stated("g", &[Kind::Span, Kind::Word], 144))).unwrap();
        assert!(!reader.contains("may be stored into"), "{reader}");
        for parameters in ["out: span, text: span, count", "out: span mut, text: span mut, count"] {
            let refused = exports_rs(&format!("m.hthr\tw\t{parameters}\n"), &assembly).unwrap_err();
            assert!(refused.contains("its compiled code takes `(span mut, span, word)`"), "{parameters}: {refused}");
        }
    }

    // The table cannot declare what the code does not take: a span's parts
    // swapped with a word, a word passed as a span, a parameter too few.
    #[test]
    fn a_declaration_the_code_does_not_take_is_refused() {
        let assembly = |_: &str| Ok(stated("g", &[Kind::Span, Kind::Word], 144));
        for parameters in ["count, text: span", "text, count", "text: span", "text: span, count, more", "text: span, count: span"] {
            let refused = exports_rs(&format!("m.hthr\tg\t{parameters}\n"), &assembly).unwrap_err();
            assert!(refused.contains("its compiled code takes `(span, word)`"), "{parameters}: {refused}");
        }
        for (row, why) in [("m.hthr\tg\n", "is not `<module>"), ("m.hthr\tg\ttext: bytes\n", "no kind of parameter"),
            ("m.hthr\tg\ta, a\n", "is one twice"), ("m.hthr\tg\ta\nm.hthr\tg\ta\n", "twice")] {
            let refused = exports_rs(row, &assembly).unwrap_err();
            assert!(refused.contains(why), "{row}: {refused}");
        }
    }

    // A method is a row by its path, exported under the symbol its path
    // derives or the one written before it; the symbol is its label, its
    // file and its Rust name, and the doc names the method.
    #[test]
    fn a_method_is_exported_under_its_symbol() {
        for (function, symbol) in [("f", "f"), ("Sha256::update", "sha256_update"), ("List::raise_letters", "list_raise_letters"),
            ("HashMap::get", "hash_map_get"), ("HTTPServer::run", "http_server_run"), ("U8x4::splat", "u8x4_splat"), ("A::B::c", "a_b_c")] {
            assert_eq!(symbol_of(function).as_deref(), Some(symbol), "{function}");
        }
        for function in ["", "List::", "::f", "List::9f", "List:f", "a-b"] { assert_eq!(symbol_of(function), None, "{function}"); }
        let manifest = "m.hthr\tList::raise_letters\ttext: span mut, count, from\nm.hthr\tlift = Sha256::update\tctx: span mut\n";
        let rows = exports(manifest).unwrap();
        assert_eq!((rows[0].function.as_str(), rows[0].symbol.as_str(), rows[0].file()), ("List::raise_letters", "list_raise_letters", "list_raise_letters"));
        assert_eq!((rows[1].function.as_str(), rows[1].symbol.as_str()), ("Sha256::update", "lift"));
        let assembly = |symbol: &str| Ok(match symbol {
            "list_raise_letters" => stated("list_raise_letters", &[Kind::SpanMut, Kind::Word, Kind::Word], 240),
            "lift" => stated("lift", &[Kind::SpanMut], 120),
            other => return Err(format!("{other}.s was read")),
        });
        let text = exports_rs(manifest, &assembly).unwrap();
        assert!(text.contains("linked!(\"list_raise_letters.s\");\nlinked!(\"lift.s\");\n"), "{text}");
        assert!(text.contains("/// `List::raise_letters` of `m.hthr`. STACK: 240 bytes.\npub fn list_raise_letters(text: &mut [u8], count: u64, from: u64) -> u64 {"), "{text}");
        assert!(text.contains("// SAFETY (`list_raise_letters_native_sysv_entry` applies") &&
            text.contains("`list_raise_letters_native_returns` to this entry)"), "{text}");
        assert!(text.contains("unsafe { raw::lift(ctx.as_mut_ptr(), ctx.len() as u64) }"), "{text}");
        // An entry is named by the symbol of the export whose program it is in.
        let entry = exports("m.hthr\tstep\ta\tlist_scan\nm.hthr\tList::scan\ttext: span\n").unwrap();
        assert_eq!(entry[0].file(), "list_scan");
    }

    // An `owned fn`'s `.s` header, as `compile-owned --asm` writes it
    // (`owned_image::signature` at the symbol, `SysvStack::line`,
    // the precondition closed or open).
    fn owned_stated(symbol: &str, params: &[crate::owned_image::Param], results: &[crate::owned_image::Layout], guarded: bool) -> String {
        owned_stated_at(symbol, params, results, guarded, true)
    }

    fn owned_stated_at(symbol: &str, params: &[crate::owned_image::Param], results: &[crate::owned_image::Layout], guarded: bool, closed: bool) -> String {
        use crate::owned_image as image;
        let mut_words = params.iter().filter(|p| p.mode == image::Mode::Write && matches!(p.layout, image::Layout::Word(_))).count();
        let lowered = image::Lowered { bytes: vec![0xc3], program_len: 1, labels: vec![0], parameters: params.iter().flat_map(|p| p.layout.kinds().to_vec()).collect(),
            results: vec![false; results.len() + mut_words], budget: 4096, guarded, room: 40 };
        let precondition = if closed { format!("closed (`m_{symbol}_pres_total`, `SpecTotal`): …") } else { format!("open: no `{symbol}_pres_total` …") };
        let (boundary, stack) = image::sysv_prefix(&lowered, &image::StackArrays::default(), &image::narrow_words(params))
            .map(|adapter| (adapter.stack.frame.certified_by(&format!("{symbol}_certificate.hthr")), adapter.stack.line()))
            .unwrap_or_default();
        format!("# Heather `owned fn` m::{symbol}\n# {boundary}\n\
            # signature: {}\n# C: …\n# {}\n# precondition: {precondition}\n\t.intel_syntax noprefix\n",
            image::signature(symbol, params, results), stack)
    }

    fn owned_param(name: &str, layout: crate::owned_image::Layout, mode: crate::owned_image::Mode) -> crate::owned_image::Param {
        crate::owned_image::Param { name: name.into(), layout, mode }
    }

    // What `compile-owned` writes reads back: words of each width, sequences
    // lent to read and to write, records lent to read and to write, 0..=9
    // answers, and optional `# abi:` overlays for `SInt` and niche `Option`.
    #[test]
    fn an_owned_signature_reads_back() {
        use crate::owned_image::{Layout, Mode, SeqElem};
        let params = [owned_param("parent", Layout::Seq(SeqElem::Word(8)), Mode::Write), owned_param("text", Layout::Seq(SeqElem::Word(1)), Mode::Read),
            owned_param("n", Layout::Word(8), Mode::Read), owned_param("b", Layout::Word(1), Mode::Read)];
        for (results, words) in [
            (vec![], vec![]),
            (vec![Layout::Word(4)], vec![WordAbi::Unsigned(4)]),
            (vec![Layout::Word(8), Layout::Word(2)], vec![WordAbi::Unsigned(8), WordAbi::Unsigned(2)]),
            (vec![Layout::Word(8), Layout::Word(4), Layout::Word(1)], vec![WordAbi::Unsigned(8), WordAbi::Unsigned(4), WordAbi::Unsigned(1)]),
        ] {
            let read = OwnedSignature::read(&owned_stated("uf", &params, &results, false), "uf").unwrap();
            // Unguarded <= 6 word args: 0 shim stack for <= 2 results,
            // Indirect results save the hidden destination and the return
            // address. No extra register save is needed to scatter words.
            let expected_stack = if results.len() >= 3 { 16 } else { 0 } + 40;
            assert_eq!(read, OwnedSignature {
                params: vec![
                    ("parent".into(), OwnedParam::Seq { elem: WordAbi::Unsigned(8), write: true }),
                    ("text".into(), OwnedParam::Seq { elem: WordAbi::Unsigned(1), write: false }),
                    ("n".into(), OwnedParam::Word(WordAbi::Unsigned(8))),
                    ("b".into(), OwnedParam::Word(WordAbi::Unsigned(1))),
                ],
                results: words,
                soa_groups: Vec::new(),
                stack: crate::owned_image::SysvStack {
                    frame: if results.len() >= 3 { crate::owned_image::SysvFrame::Wide { args: 6, results: results.len(), budget: None } }
                        else { crate::owned_image::SysvFrame::Direct },
                    shim: expected_stack - 40, entry: 40, total: expected_stack, guarded: false, budget: 4096,
                },
                closed: true,
            });
        }
        // Records lent to read and to write.
        let rec_params = [
            owned_param("st", Layout::Record(vec![8, 4]), Mode::Write),
            owned_param("cfg", Layout::Record(vec![1, 8]), Mode::Read),
        ];
        let read_rec = OwnedSignature::read(&owned_stated("step", &rec_params, &[Layout::Word(8)], false), "step").unwrap();
        assert_eq!(read_rec.params, vec![
            ("st".into(), OwnedParam::Record { fields: vec![WordAbi::Unsigned(8), WordAbi::Unsigned(4)], write: true }),
            ("cfg".into(), OwnedParam::Record { fields: vec![WordAbi::Unsigned(1), WordAbi::Unsigned(8)], write: false }),
        ]);
        // Optional `# abi:` overlay refining record field types (`{u64, i64}`).
        let rec_abi_asm = format!(
            "{}# abi: (&mut {{u64, i64}}, i64) -> i64\n",
            owned_stated(
                "slot_add",
                &[owned_param("s", Layout::Record(vec![8, 8]), Mode::Write), owned_param("d", Layout::Word(8), Mode::Read)],
                &[Layout::Word(8)],
                false,
            )
        );
        let read_rec_abi = OwnedSignature::read(&rec_abi_asm, "slot_add").unwrap();
        assert_eq!(read_rec_abi.params, vec![
            ("s".into(), OwnedParam::Record { fields: vec![WordAbi::Unsigned(8), WordAbi::Signed(8)], write: true }),
            ("d".into(), OwnedParam::Word(WordAbi::Signed(8))),
        ]);
        assert_eq!(read_rec_abi.results, vec![WordAbi::Signed(8)]);
        // Optional `# abi:` overlay for signed words and niche `Option`.
        let abi_asm = format!(
            "{}# abi: (&mut [i64], Option<u64, niche=0>) -> (i64, Option<u32, niche=4294967295>)\n",
            owned_stated(
                "rich",
                &[owned_param("xs", Layout::Seq(SeqElem::Word(8)), Mode::Write), owned_param("k", Layout::Word(8), Mode::Read)],
                &[Layout::Word(8), Layout::Word(4)],
                false,
            )
        );
        let read_abi = OwnedSignature::read(&abi_asm, "rich").unwrap();
        assert_eq!(read_abi.params, vec![
            ("xs".into(), OwnedParam::Seq { elem: WordAbi::Signed(8), write: true }),
            ("k".into(), OwnedParam::Word(WordAbi::OptionNiche { bytes: 8, niche: 0 })),
        ]);
        assert_eq!(read_abi.results, vec![
            WordAbi::Signed(8),
            WordAbi::OptionNiche { bytes: 4, niche: u64::from(u32::MAX) },
        ]);
        assert!(!OwnedSignature::read(&owned_stated_at("uf", &[], &[], false, false), "uf").unwrap().closed);
        let unstated = owned_stated("uf", &[], &[], false).replace("# precondition:", "# pre:");
        assert!(OwnedSignature::read(&unstated, "uf").unwrap_err().contains("states no precondition"));
        assert!(OwnedSignature::read(&owned_stated("uf", &[], &[], true), "uf").unwrap().stack.guarded);
        assert!(OwnedSignature::read(&owned_stated("uf", &[], &[], false), "u").unwrap_err().contains("states no signature"));
        assert!(OwnedSignature::read("# signature: uf() -> u64\n", "uf").unwrap_err().contains("states no stack"));
        // Record slices (`&[{u8, u32, u32}]` and `# abi:` overlay `&mut [{u32, i64}]`).
        let rseq_asm = format!(
            "{}# abi: (&mut [{{u32, i64}}], &[{{u8, u32, u32}}]) -> i64\n",
            owned_stated(
                "mix_step",
                &[
                    owned_param("scores", Layout::Seq(SeqElem::Record(vec![4, 8])), Mode::Write),
                    owned_param("toks", Layout::Seq(SeqElem::Record(vec![1, 4, 4])), Mode::Read),
                ],
                &[Layout::Word(8)],
                false,
            )
        );
        let read_rseq = OwnedSignature::read(&rseq_asm, "mix_step").unwrap();
        assert_eq!(read_rseq.params, vec![
            ("scores".into(), OwnedParam::SeqRecord { fields: vec![WordAbi::Unsigned(4), WordAbi::Signed(8)], write: true }),
            ("toks".into(), OwnedParam::SeqRecord { fields: vec![WordAbi::Unsigned(1), WordAbi::Unsigned(4), WordAbi::Unsigned(4)], write: false }),
        ]);
        assert_eq!(read_rseq.results, vec![WordAbi::Signed(8)]);
        // What crates/linked does not take yet is refused by name.
        for (params, results, why) in [
            (vec![owned_param("xs", Layout::Seq(SeqElem::Word(8)), Mode::Take)], vec![], "takes `xs: move [u64]`"),
            (vec![owned_param("line", Layout::Seq(SeqElem::Word(1)), Mode::Read)], vec![Layout::Word(8), Layout::Seq(SeqElem::Word(1))], "answers `u64, &[u8]`"),
            (vec![], vec![Layout::Word(8); 10], "answers 10 words"),
            (vec![owned_param("self", Layout::Word(8), Mode::Read)], vec![], "`self` is no Rust parameter's name"),
        ] {
            let refused = OwnedSignature::read(&owned_stated("f", &params, &results, false), "f").unwrap_err();
            assert!(refused.contains(why), "{why}: {refused}");
        }
    }

    #[test]
    fn owned_rs_wraps_records_sret_and_typed_abi() {
        use crate::owned_image::{Layout, Mode, SeqElem};
        let assembly = |symbol: &str| Ok(match symbol {
            "ring_step" => owned_stated(
                "ring_step",
                &[
                    owned_param("st", Layout::Record(vec![8, 8, 4]), Mode::Write),
                    owned_param("hdr", Layout::Record(vec![1, 8]), Mode::Read),
                ],
                &[Layout::Word(8), Layout::Word(8), Layout::Word(4)],
                false,
            ),
            "signed_find" => format!(
                "{}# abi: (&[i64], i64, Option<u64, niche=0>) -> Option<u32, niche=4294967295>\n",
                owned_stated(
                    "signed_find",
                    &[
                        owned_param("xs", Layout::Seq(SeqElem::Word(8)), Mode::Read),
                        owned_param("target", Layout::Word(8), Mode::Read),
                        owned_param("hint", Layout::Word(8), Mode::Read),
                    ],
                    &[Layout::Word(4)],
                    false,
                )
            ),
            "slot_add_i64" => format!(
                "{}# abi: (&mut {{u64, i64}}, i64) -> i64\n",
                owned_stated(
                    "slot_add_i64",
                    &[
                        owned_param("s", Layout::Record(vec![8, 8]), Mode::Write),
                        owned_param("delta", Layout::Word(8), Mode::Read),
                    ],
                    &[Layout::Word(8)],
                    false,
                )
            ),
            other => return Err(format!("{other}.s was read")),
        });
        let text = owned_rs("m.hthr\tring_step\nm.hthr\tsigned_find\nm.hthr\tslot_add_i64\n", "", &assembly).unwrap();
        // Naturally-aligned record uses #[repr(C)] + Debug/PartialEq; unaligned uses #[repr(C, packed)].
        assert!(text.contains("#[repr(C)]\n#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]\npub struct ring_step_st {"), "{text}");
        assert!(text.contains("#[repr(C, packed)]\n#[derive(Clone, Copy, Default)]\npub struct ring_step_hdr {"), "{text}");
        assert!(text.contains("pub fn ring_step(st: &mut ring_step_st, hdr: &ring_step_hdr) -> (u64, u64, u32) {"), "{text}");
        assert!(text.contains("pub struct ring_step_answer {\n        pub w0: u64,\n        pub w1: u64,\n        pub w2: u64,\n    }"), "{text}");
        assert!(text.contains("(answer.w0 as u64, answer.w1 as u64, answer.w2 as u32)"), "{text}");
        // Signed slice/scalar + niche Option<NonZeroU64> param + niche Option<u32> result.
        assert!(text.contains("pub fn signed_find(xs: &[i64], target: i64, hint: Option<core::num::NonZeroU64>) -> Option<u32> {"), "{text}");
        assert!(text.contains("xs.as_ptr() as *const u64, xs.len() as u64, target as u64, match hint { None => 0, Some(v) => v.get() }"), "{text}");
        assert!(text.contains("if raw_v == 4294967295u32 { None } else { Some(raw_v) }"), "{text}");
        // Typed record field `{u64, i64}` generates `pub f0: u64, pub f1: i64`.
        assert!(text.contains("pub struct slot_add_i64_s {\n    pub f0: u64,\n    pub f1: i64,\n}"), "{text}");
        assert!(text.contains("pub fn slot_add_i64(s: &mut slot_add_i64_s, delta: i64) -> i64 {"), "{text}");
    }

    #[test]
    fn owned_rs_wraps_record_slices_packed_and_aligned() {
        use crate::owned_image::{Layout, Mode, SeqElem};
        let assembly = |symbol: &str| Ok(match symbol {
            "scan_mix" => format!(
                "{}# abi: (&[{{u8, u32, u32}}], &mut [{{u32, i64}}]) -> i64\n",
                owned_stated(
                    "scan_mix",
                    &[
                        owned_param("toks", Layout::Seq(SeqElem::Record(vec![1, 4, 4])), Mode::Read),
                        owned_param("scores", Layout::Seq(SeqElem::Record(vec![4, 8])), Mode::Write),
                    ],
                    &[Layout::Word(8)],
                    false,
                )
            ),
            "scan_align" => owned_stated(
                "scan_align",
                &[
                    // 1 + 1 + 2 + 4 = 8 bytes, naturally aligned & zero trailing padding -> #[repr(C)].
                    owned_param("good", Layout::Seq(SeqElem::Record(vec![1, 1, 2, 4])), Mode::Read),
                    // 8 + 4 = 12 bytes, trailing padding in #[repr(C)] (size 16 != 12) -> #[repr(C, packed)].
                    owned_param("tail", Layout::Seq(SeqElem::Record(vec![8, 4])), Mode::Write),
                ],
                &[Layout::Word(8)],
                false,
            ),
            other => return Err(format!("{other}.s was read")),
        });
        let text = owned_rs("m.hthr\tscan_mix\nm.hthr\tscan_align\n", "", &assembly).unwrap();
        assert!(text.contains("#[repr(C, packed)]\n#[derive(Clone, Copy, Default)]\npub struct scan_mix_toks_elem {\n    pub f0: u8,\n    pub f1: u32,\n    pub f2: u32,\n}"), "{text}");
        assert!(text.contains("#[repr(C, packed)]\n#[derive(Clone, Copy, Default)]\npub struct scan_mix_scores_elem {\n    pub f0: u32,\n    pub f1: i64,\n}"), "{text}");
        assert!(text.contains("pub unsafe fn scan_mix(toks: *const u8, toks_len: u64, scores: *mut u8, scores_len: u64) -> u64;"), "{text}");
        assert!(text.contains("pub fn scan_mix(toks: &[scan_mix_toks_elem], scores: &mut [scan_mix_scores_elem]) -> i64 {"), "{text}");
        assert!(text.contains("toks.as_ptr().cast::<u8>(), toks.len() as u64, scores.as_mut_ptr().cast::<u8>(), scores.len() as u64"), "{text}");
        assert!(text.contains("#[repr(C)]\n#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]\npub struct scan_align_good_elem {"), "{text}");
        assert!(text.contains("#[repr(C, packed)]\n#[derive(Clone, Copy, Default)]\npub struct scan_align_tail_elem {"), "{text}");
    }

    #[test]
    fn owned_rs_wraps_flattened_soa_records_and_mut_words() {
        use crate::owned_image::{Layout, Mode, SeqElem};
        let assembly = |symbol: &str| Ok(match symbol {
            "ring_buf_push_i64" => format!(
                "{}# abi: (&mut u64, &mut u64, &mut u64, &mut [i64], i64)\n",
                owned_stated(
                    "ring_buf_push_i64",
                    &[
                        owned_param("rb_head", Layout::Word(8), Mode::Write),
                        owned_param("rb_len", Layout::Word(8), Mode::Write),
                        owned_param("rb_cap", Layout::Word(8), Mode::Write),
                        owned_param("rb_buf", Layout::Seq(SeqElem::Word(8)), Mode::Write),
                        owned_param("v", Layout::Word(8), Mode::Read),
                    ],
                    &[],
                    false,
                )
            ),
            "ring_buf_pop_i64" => format!(
                "{}# abi: (&mut u64, &mut u64, &mut u64, &mut [i64]) -> i64\n",
                owned_stated(
                    "ring_buf_pop_i64",
                    &[
                        owned_param("rb_head", Layout::Word(8), Mode::Write),
                        owned_param("rb_len", Layout::Word(8), Mode::Write),
                        owned_param("rb_cap", Layout::Word(8), Mode::Write),
                        owned_param("rb_buf", Layout::Seq(SeqElem::Word(8)), Mode::Write),
                    ],
                    &[Layout::Word(8)],
                    false,
                )
            ),
            "inc_signed" => format!(
                "{}# abi: (&mut i64, i64)\n",
                owned_stated(
                    "inc_signed",
                    &[
                        owned_param("acc", Layout::Word(8), Mode::Write),
                        owned_param("delta", Layout::Word(8), Mode::Read),
                    ],
                    &[],
                    false,
                )
            ),
            other => return Err(format!("{other}.s was read")),
        });
        let text = owned_rs("m.hthr\tring_buf_push_i64\nm.hthr\tring_buf_pop_i64\nm.hthr\tinc_signed\n", "", &assembly).unwrap();
        // Void surface result + 3 `&mut u64` params -> 3-word sret answer written back.
        assert!(text.contains("pub struct ring_buf_push_i64_answer {\n        pub w0: u64,\n        pub w1: u64,\n        pub w2: u64,\n    }"), "{text}");
        assert!(text.contains("pub unsafe fn ring_buf_push_i64(rb_head: u64, rb_len: u64, rb_cap: u64, rb_buf: *mut u64, rb_buf_len: u64, v: u64) -> ring_buf_push_i64_answer;"), "{text}");
        assert!(text.contains("pub fn ring_buf_push_i64(rb_head: &mut u64, rb_len: &mut u64, rb_cap: &mut u64, rb_buf: &mut [i64], v: i64) {"), "{text}");
        assert!(text.contains("*rb_head = answer.w0 as u64;\n    *rb_len = answer.w1 as u64;\n    *rb_cap = answer.w2 as u64;"), "{text}");
        // `i64` surface result + 3 `&mut u64` params -> 4-word sret answer: w0 is return value, w1..w3 are writebacks.
        assert!(text.contains("pub struct ring_buf_pop_i64_answer {\n        pub w0: u64,\n        pub w1: u64,\n        pub w2: u64,\n        pub w3: u64,\n    }"), "{text}");
        assert!(text.contains("pub fn ring_buf_pop_i64(rb_head: &mut u64, rb_len: &mut u64, rb_cap: &mut u64, rb_buf: &mut [i64]) -> i64 {"), "{text}");
        assert!(text.contains("*rb_head = answer.w1 as u64;\n    *rb_len = answer.w2 as u64;\n    *rb_cap = answer.w3 as u64;\n    answer.w0 as i64"), "{text}");
        // Single `&mut i64` param, void result -> raw returns `u64`, wrapper decodes `i64` writeback.
        assert!(text.contains("pub unsafe fn inc_signed(acc: u64, delta: u64) -> u64;"), "{text}");
        assert!(text.contains("pub fn inc_signed(acc: &mut i64, delta: i64) {"), "{text}");
        assert!(text.contains("raw::inc_signed(*acc as u64, delta as u64)"), "{text}");
        assert!(text.contains("*acc = (answer) as i64;"), "{text}");
    }

    #[test]
    fn owned_rs_emits_zero_cost_soa_view_structs_and_wrappers() {
        use crate::owned_image::{Layout, Mode, SeqElem};
        let assembly = |symbol: &str| Ok(match symbol {
            "ring_buf_push_i64" => format!(
                "{}# abi: (&mut u64, &mut u64, &mut u64, &mut [i64], i64) -> u64\n# soa: rb(head, len, cap, buf)\n",
                owned_stated(
                    "ring_buf_push_i64",
                    &[
                        owned_param("rb_head", Layout::Word(8), Mode::Write),
                        owned_param("rb_len", Layout::Word(8), Mode::Write),
                        owned_param("rb_cap", Layout::Word(8), Mode::Write),
                        owned_param("rb_buf", Layout::Seq(SeqElem::Word(8)), Mode::Write),
                        owned_param("val", Layout::Word(8), Mode::Read),
                    ],
                    &[Layout::Word(8)],
                    false,
                )
            ),
            "ring_buf_get_u64" => format!(
                "{}# soa: rb(head, len, cap, buf)\n",
                owned_stated(
                    "ring_buf_get_u64",
                    &[
                        owned_param("rb_head", Layout::Word(8), Mode::Read),
                        owned_param("rb_len", Layout::Word(8), Mode::Read),
                        owned_param("rb_cap", Layout::Word(8), Mode::Read),
                        owned_param("rb_buf", Layout::Seq(SeqElem::Word(8)), Mode::Read),
                        owned_param("idx", Layout::Word(8), Mode::Read),
                        owned_param("fallback", Layout::Word(8), Mode::Read),
                    ],
                    &[Layout::Word(8)],
                    false,
                )
            ),
            other => return Err(format!("{other}.s was read")),
        });
        let text = owned_rs("m.hthr\tring_buf_push_i64\nm.hthr\tring_buf_get_u64\n", "", &assembly).unwrap();
        // Flat signatures stay intact alongside the companion view structs and `_view` wrappers.
        assert!(text.contains("pub fn ring_buf_push_i64(rb_head: &mut u64, rb_len: &mut u64, rb_cap: &mut u64, rb_buf: &mut [i64], val: i64) -> u64 {"), "{text}");
        assert!(text.contains("pub struct ring_buf_push_i64_rb<'a> {\n    pub head: u64,\n    pub len: u64,\n    pub cap: u64,\n    pub buf: &'a mut [i64],\n}"), "{text}");
        assert!(text.contains("#[inline]\npub fn ring_buf_push_i64_view(rb: &mut ring_buf_push_i64_rb<'_>, val: i64) -> u64 {\n    ring_buf_push_i64(&mut rb.head, &mut rb.len, &mut rb.cap, rb.buf, val)\n}"), "{text}");
        assert!(text.contains("pub struct ring_buf_get_u64_rb<'a> {\n    pub head: u64,\n    pub len: u64,\n    pub cap: u64,\n    pub buf: &'a [u64],\n}"), "{text}");
        assert!(text.contains("#[inline]\npub fn ring_buf_get_u64_view(rb: &ring_buf_get_u64_rb<'_>, idx: u64, fallback: u64) -> u64 {\n    ring_buf_get_u64(rb.head, rb.len, rb.cap, rb.buf, idx, fallback)\n}"), "{text}");
        // Malformed `# soa:` metadata is refused cleanly.
        let bad = format!(
            "{}# soa: rb(missing)\n",
            owned_stated("ring_buf_get_u64", &[owned_param("rb_head", Layout::Word(8), Mode::Read)], &[Layout::Word(8)], false)
        );
        assert!(OwnedSignature::read(&bad, "ring_buf_get_u64").unwrap_err().contains("does not match contiguous parameters"));
    }

    #[test]
    fn checked_headers_have_unambiguous_bounds_and_preconditions() {
        let checked = owned_stated("f", &[], &[], false);
        for key in ["# signature: ", "# stack: ", "# precondition: "] {
            let line = checked.lines().find(|s| s.starts_with(key)).unwrap();
            let bad = checked.replace(line, &format!("{line}\n{line}"));
            assert!(OwnedSignature::read(&bad, "f").unwrap_err().contains("duplicate"));
        }
        for (before, after) in [
            ("room 40", "room 39"),
            ("shim's 0", "shim's 18446744073709551615"),
            ("guarded calls: none", "guarded calls: "),
            ("closed (", "unchecked ("),
        ] {
            let changed = checked.replace(before, after);
            assert!(OwnedSignature::read(&changed, "f").is_err(), "accepted {after}");
        }
    }

    #[test]
    fn stack_header_must_match_the_adapter_even_when_the_sum_is_right() {
        use crate::owned_image::{Layout, Mode, SeqElem, StackArrays};
        let xs = owned_param("xs", Layout::Seq(SeqElem::Word(8)), Mode::Read);
        let triple = owned_stated("f", &[xs], &vec![Layout::Word(8); 3], false);
        let bad = triple.replace("stack: 56 ", "stack: 40 ").replace("shim's 16 ", "shim's 0 ");
        assert!(owned_rs("m.hthr\tf\n", "", &|_| Ok(bad.clone())).unwrap_err().contains("inconsistent stack"));

        // Five public words plus two hidden pairs need four private
        // argument slots. Each array is separately rounded up to 16.
        let params = (0..5).map(|i| owned_param(&format!("x{i}"), Layout::Word(8), Mode::Read)).collect::<Vec<_>>();
        let arrays = StackArrays(vec![(1, 1), (4, 5)]);
        let text = owned_stated("f", &params, &[], false)
            .replace("direct System V", "stack-array System V")
            .replace("stack: 40 ", "stack: 136 ").replace("shim's 0 ", "shim's 96 ")
            .replace("# C:", &format!("# {}\n# C:", arrays.header()));
        assert_eq!(OwnedSignature::read(&text, "f").unwrap().stack.shim, 96);
        for bad in [text.replace("[u32; 5]", "[u32; 4]"), text.replace("48 bytes", "32 bytes"),
                    text.replace("[u8; 1]", "[u8; 18446744073709551615]")] {
            assert!(OwnedSignature::read(&bad, "f").unwrap_err().contains("inconsistent stack"));
        }
    }

    #[test]
    fn closed_preconditions_do_not_certify_an_external_shim() {
        let checked = owned_stated("f", &[], &[], false);
        let header = checked.lines().nth(1).unwrap();
        for changed in [
            String::new(),
            "# The program's bytes are certified by f_certificate.hthr; the System V shim around them is outside the proof.".into(),
            "# The program's bytes are NOT certified (--no-certify); the System V shim around them is outside the proof.".into(),
            header.replace("f_certificate.hthr", "another_certificate.hthr"),
            format!("{header}\n{header}"),
        ] {
            let text = checked.replace(header, &changed);
            assert!(OwnedSignature::read(&text, "f").unwrap().closed);
            let why = owned_rs("m.hthr\tf\n", "", &|_| Ok(text.clone())).unwrap_err();
            assert!(why.contains("no certified System V entry"), "{why}");
        }
        let hidden = checked.replace("direct System V", "hidden-result System V");
        let why = owned_rs("m.hthr\tf\n", "", &|_| Ok(hidden.clone())).unwrap_err();
        assert!(why.contains("no certified System V entry"), "{why}");
    }

    // A wrapper takes slices where the code takes an address and a count,
    // `&mut` where it writes; two answers come back as a pair; a guarded
    // program, and a symbol either table already has, are refused.
    #[test]
    fn an_owned_export_is_wrapped_over_slices() {
        use crate::owned_image::{Layout, Mode, SeqElem};
        let assembly = |symbol: &str| Ok(match symbol {
            "uf_union" => owned_stated("uf_union", &[owned_param("parent", Layout::Seq(SeqElem::Word(8)), Mode::Write), owned_param("n", Layout::Word(8), Mode::Read),
                owned_param("type", Layout::Word(4), Mode::Read)], &[Layout::Word(8)], false),
            "scan" => owned_stated_at("scan", &[owned_param("text", Layout::Seq(SeqElem::Word(1)), Mode::Read), owned_param("i", Layout::Word(8), Mode::Read)],
                &[Layout::Word(8), Layout::Word(4)], false, false),
            "spin" => owned_stated("spin", &[], &[], true),
            other => return Err(format!("{other}.s was read")),
        });
        let text = owned_rs("# comment\nm.hthr\tuf_union\nk.hthr\tscan\n", "", &assembly).unwrap();
        assert!(text.contains("linked!(\"uf_union.s\");\nlinked!(\"scan.s\");\n"), "{text}");
        assert!(text.contains("        pub unsafe fn uf_union(parent: *mut u64, parent_len: u64, n: u64, r#type: u32) -> u64;\n"), "{text}");
        assert!(text.contains("/// `owned fn uf_union` of `m.hthr`. STACK: 40 bytes.\npub fn uf_union(parent: &mut [u64], n: u64, r#type: u32) -> u64 {"), "{text}");
        assert!(text.contains("unsafe { raw::uf_union(parent.as_mut_ptr(), parent.len() as u64, n, r#type) }"), "{text}");
        assert!(text.contains("`parent` is a\n    //   `&mut` borrow"), "{text}");
        assert!(text.contains("pub struct scan_answer {"), "{text}");
        assert!(text.contains("pub unsafe fn scan(text: *const u8, text_len: u64, i: u64) -> scan_answer;"), "{text}");
        // Closed: safe, the certificate's `_pres_total` cited; open: `unsafe`,
        // the precondition the caller's.
        assert!(text.contains("`_pres_total` (`SpecTotal`, spec_closed.hthr) proves it"), "{text}");
        assert!(text.contains("/// # Safety\n///\n/// The arguments meet the program's precondition (`spec_pres`)"), "{text}");
        assert!(text.contains("pub unsafe fn scan(text: &[u8], i: u64) -> (u64, u32) {"), "{text}");
        assert!(text.contains("`# Safety`, the caller's to meet."), "{text}");
        assert!(text.contains("(answer.first as u64, answer.second as u32)"), "{text}");
        for (table, runtime, why) in [
            ("m.hthr\tspin\n", "", "has a guarded call"),
            ("m.hthr\tuf_union\nk.hthr\tuf_union\n", "", "are both exported as `uf_union`"),
            ("m.hthr\tuf_union\n", "n.hthr\tuf_union\ta\n", "which EXPORTS.tsv exports `uf_union` of `n.hthr` as"),
            ("m.hthr\tList::f\n", "", "is an `owned fn`'s name"),
            ("m.hthr\tf\tmore\n", "", "is not `<module>\\t<function>`"),
        ] {
            let refused = owned_rs(table, runtime, &assembly).unwrap_err();
            assert!(refused.contains(why), "{table}: {refused}");
        }
        // A symbol written before the name is the label read.
        assert!(owned_rs("m.hthr\tscan = scan_bytes\n", "", &assembly).unwrap().contains("/// `owned fn scan_bytes` of `m.hthr`."));
    }

    // Two rows that would be one symbol are refused, naming both and the
    // symbol; so is a path that is no path, and a method as an entry.
    #[test]
    fn a_symbol_two_rows_derive_is_refused() {
        for (table, why) in [
            ("m.hthr\tList::raise_letters\ta\nn.hthr\tlist_raise_letters\tb\n",
                "`list_raise_letters` of `n.hthr` and `List::raise_letters` of `m.hthr` are both exported as `list_raise_letters`"),
            ("m.hthr\tSha256::update\ta\nm.hthr\tsha256_update = List::sha256_update\ta\n",
                "`List::sha256_update` of `m.hthr` and `Sha256::update` of `m.hthr` are both exported as `sha256_update`"),
            ("m.hthr\tList::f\ta\nm.hthr\tList::f\ta\n", "lists `List::f` twice"),
            ("m.hthr\tList::9f\ta\n", "the function is a name or a method's path"),
            ("m.hthr\t9s = List::f\ta\n", "the function is a name or a method's path"),
            ("m.hthr\ts = \ta\n", "the function is a name or a method's path"),
            ("m.hthr\tList::step\ta\tscan\nm.hthr\tscan\ta\n", "`List::step` is a method, and an entry"),
        ] {
            let refused = exports(table).unwrap_err();
            assert!(refused.contains(why), "{table}: {refused}");
        }
    }
}
