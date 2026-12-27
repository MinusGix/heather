use super::*;

// ## The header

impl Type {
    pub(super) fn c(self) -> String {
        match self {
            Self::Bit => "bool".into(),
            Self::Word(bits) => format!("uint{bits}_t"),
            Self::Buffer(bits) => format!("uint{bits}_t *"),
        }
    }
    /// How many registers it takes.
    pub fn words(self) -> usize { if matches!(self, Self::Buffer(_)) { 2 } else { 1 } }
}

/// A field `first` that has a register for itself, whatever follows it.
pub(super) fn whole(t: Type, name: &str) -> String {
    let bytes = match t { Type::Bit => 1, Type::Word(bits) => bits / 8, Type::Buffer(_) => 8 };
    let room = if bytes < 8 { format!("    uint8_t unused[{}];\n", 8 - bytes) } else { String::new() };
    format!("    {} {name};\n{room}", t.c())
}

/// A name that C allows, and that isn't among `taken`.
pub(super) fn c_name(name: &str, i: usize, taken: &mut Vec<String>) -> String {
    let plain = valid(name) && name != "_";
    let mut out = if plain { name.to_owned() } else { format!("x{i}") };
    while taken.contains(&out) || RESERVED.split_whitespace().any(|word| word == out) { out.push('_') }
    taken.push(out.clone());
    out
}

pub(super) const RESERVED: &str = "auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while bool true false alignas alignof asm and or not xor bitand bitor catch class compl constexpr delete explicit export final friend mutable namespace new noexcept nullptr operator private protected public template this throw try typename using virtual main";

/// Functions of the C library that a C compiler knows, or calls by itself.
pub(super) const LIBC: &str = "memchr memcmp memcpy memmove memset strchr strcmp strcpy strlen strncmp abs div exit free malloc printf";

pub(super) fn valid(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Why a function can't have this name in C.
pub(in crate::build) fn bad_name(name: &str) -> Option<&'static str> {
    let taken = RESERVED.split_whitespace().any(|word| word == name) || name.starts_with('_') || name.ends_with("_t");
    if !valid(name) { Some("C names have only letters, digits and `_`. Rename the function") }
    else if taken { Some("C has another meaning for this name. Rename the function") } else { None }
}

impl Compiled<'_> {
    /// The names of the values that the routine takes, as a list in Heather.
    pub(super) fn value_names(&self) -> String {
        let all = self.params.iter().flat_map(|p| (0..p.passed.len()).map(move |i| if p.passed.len() == 1 { p.name.clone() } else { format!("{}.{}", p.name, i + 1) }));
        format!("[{}]", all.map(|name| short_literal(&name)).collect::<Vec<_>>().join(", "))
    }

    pub(super) fn part(&self) -> String { format!("Native::part({}::native)", self.name) }

    /// The function as other files can call it, once it is compiled.
    pub(super) fn exported(&self) -> String {
        let asks = if self.guard.is_some() { format!("Some({}::tests.name)", self.name) } else { "None".into() };
        format!("Native::Export::mk(b\"{0}\", {0}::native.routine, {1}, {asks})", self.name, self.separate.map_or("None".into(), |k| format!("Some({k})")))
    }

    /// The names in C for the constructors of the result. C has one space of names
    /// for all functions and constants.
    pub(super) fn constructors(&self) -> impl Iterator<Item = String> + '_ {
        self.ways.iter().filter(|_| self.ways.len() > 1).map(|w| format!("{}_{}", self.name, w.0))
    }

    /// The C type of the result, and the struct that it needs, if any.
    pub(super) fn result(&self) -> Result<(String, String), String> {
        let words = |way: &[Type]| way.iter().map(|t| t.words()).sum::<usize>();
        let most = self.ways.iter().map(|w| words(&w.1)).max().unwrap_or(0);
        let own = format!("struct {}_result", self.name);
        let fields = if let [(_, way)] = &self.ways[..] {
            match way[..] {
                [] => return Ok(("void".into(), String::new())),
                [t @ (Type::Bit | Type::Word(_))] => return Ok((t.c(), String::new())),
                [t @ Type::Buffer(_)] => format!("    {}items;\n    uint64_t length;\n", t.c()),
                [a, b] if most == 2 => format!("{}    {} second;\n", whole(a, "first"), b.c()),
                _ => return Err(format!("its result takes {most} words, and C can receive two")),
            }
        } else {
            let mut types: Vec<Type> = Vec::new();
            for t in self.ways.iter().flat_map(|w| &w.1) { if !types.contains(t) { types.push(*t) } }
            match types[..] {
                [] => return Ok(("uint64_t".into(), String::new())),
                _ if most > 1 => return Err(format!("its result takes {most} words and the number of the constructor, and C can receive two words in all")),
                [t] => format!("    uint64_t way;\n    {} value;\n", t.c()),
                _ => {
                    let mut taken = Vec::new();
                    let members: String = self.ways.iter().enumerate().filter_map(|(i, w)| Some(format!(" {} {};", w.1.first()?.c(), c_name(&w.0, i, &mut taken)))).collect();
                    format!("    uint64_t way;\n    union {{{members} }} value;\n")
                }
            }
        };
        Ok((own.clone(), format!("{own} {{\n{fields}}};\n")))
    }

    /// Its part of the header, the preconditions that it tests, and what is assumed
    /// about whoever calls it.
    pub(super) fn declaration(&self) -> (String, [Vec<String>; 2]) {
        let (result, own) = self.result().expect("tested before");
        let mut notes = vec![self.signature.clone()];
        let mut args = Vec::new();
        let mut taken = Vec::new();
        let (mut buffers, mut changed, mut assumed) = (Vec::new(), Vec::new(), Vec::new());
        for (i, p) in self.params.iter().enumerate() {
            for (j, t) in p.passed.iter().enumerate() {
                let own = if p.passed.len() == 1 { p.name.clone() } else { format!("{}_{j}", p.name) };
                let name = c_name(&own, i, &mut taken);
                match t {
                    Type::Bit => { assumed.push(format!("{name} is 0 or 1")); args.push(format!("uint64_t {name}")) }
                    Type::Word(_) => args.push(format!("{} {name}", t.c())),
                    Type::Buffer(_) => {
                        let writes = self.answer.wrote.contains(&(buffers.len() as u8 + FIRST_OWN));
                        let length = c_name(&format!("{name}_length"), i, &mut taken);
                        assumed.push(format!("{name} points to {length} items that can be read{}, or {length} is 0", if writes { " and written" } else { "" }));
                        args.push(format!("{}{}{name}", if writes { "" } else { "const " }, t.c()));
                        args.push(format!("uint64_t {length}"));
                        if writes { changed.push(name.clone()) }
                        buffers.push(name);
                    }
                }
            }
        }
        // Only a precondition can be a parameter that isn't passed.
        let mut tested: Vec<_> = self.params.iter().filter(|p| matches!(p.proofs, Proofs::Tested)).map(Param::claim).collect();
        assumed.extend(self.params.iter().filter(|p| matches!(p.proofs, Proofs::Assumed(_))).map(Param::claim));
        if !changed.is_empty() {
            notes.push(format!("Changes {}.", changed.join(" and ")));
            for (i, name) in changed.iter().enumerate() {
                let others: Vec<_> = buffers.iter().filter(|b| !changed[..=i].contains(b)).cloned().collect();
                if !others.is_empty() { tested.push(format!("{name} has no byte in common with {}", others.join(" or "))) }
            }
        }
        // Lending gives the new value back as a part of the result.
        for p in self.params.iter().filter(|p| p.text.contains(": &mut ")) {
            notes.push(format!("{} is passed by value. Its new value is returned, after any other result.", p.name));
        }
        if self.ways.len() > 1 {
            notes.push(format!("{} one of these: {}.", if own.is_empty() { "Returns" } else { "`way` is" }, self.constructors().collect::<Vec<_>>().join(", ")));
            let without: Vec<_> = self.constructors().zip(&self.ways).filter(|(_, w)| w.1.is_empty()).map(|(name, _)| name).collect();
            if !own.is_empty() && !without.is_empty() { notes.push(format!("With {} there is no value, and the field can hold anything.", without.join(" or "))) }
        }
        // The call leaves the address to return to there, too.
        notes.push(match self.answer.below {
            Some(below) => format!("Uses {} bytes of stack.", 8 * (self.answer.own + below + 1)),
            None => "It calls itself, or something that it calls does. So the stack that it uses depends on the arguments.".into(),
        });
        if LIBC.split_whitespace().any(|name| name == self.name) {
            notes.push(format!("The C library has another `{}`. In a program with this one, nothing can use that one, and\n * the program needs -fno-builtin.", self.name))
        }
        if !tested.is_empty() {
            notes.push("Tested at the start. If one of these doesn't hold, the program stops there:".into());
            notes.extend(tested.iter().map(|a| format!("  - {a}")));
        }
        if !assumed.is_empty() {
            notes.push("Assumed about the caller, who has no proof of it:".into());
            notes.extend(assumed.iter().map(|a| format!("  - {a}")));
        }
        // The header is for callers, and why there is no test is for the author.
        for p in &self.params {
            if let Proofs::Assumed(why) = &p.proofs && let Some(a) = assumed.iter_mut().find(|a| **a == p.claim()) { a.push_str(&format!(" (not tested: {why})")) }
        }
        let notes: String = notes.iter().map(|n| format!(" * {}\n", n.replace("*/", "* /").replace("/*", "/ *"))).collect();
        let args = if args.is_empty() { "void".into() } else { args.join(", ") };
        let names = if self.ways.len() > 1 { format!("enum {{ {} }};\n", self.constructors().collect::<Vec<_>>().join(", ")) } else { String::new() };
        (format!("\n/*\n{notes} */\n{names}{own}{result} {}({args});\n", self.name), [tested, assumed])
    }
}

pub(super) fn header(each: &str) -> String {
    format!("/* Written by `heather build`. The calls follow the C convention of Linux on x86-64. */\n#pragma once\n#include <stdbool.h>\n#include <stdint.h>\n\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n{each}\n#ifdef __cplusplus\n}}\n#endif\n")
}
