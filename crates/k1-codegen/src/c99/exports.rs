use super::Emitter;
use crate::{BUDGET, Error, FRAME_LIMIT, Result, erase};
use heather_k1::{Env, Expr, Kind, Node::*};
use std::{collections::HashSet, fmt::Write};

/// Scalar conversions are checked against the inferred K1 signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiType {
    /// K1 Nat.
    U64,
    /// A simple enumeration with two nullary constructors, false first.
    Bool,
    /// A Sigma or inductive value in the runtime layout. The caller must
    /// supply well-typed values with valid storage and recursion flags.
    Value,
}

/// A closed K1 function, with one parameter per source binder. Specialize
/// type arguments and discharge proof obligations before exporting.
/// With `arena`, a leading Arena * is added and faults return zero and set
/// arena->fault. Value arguments and results require this mode. Keep all
/// input and arena storage alive through the last use of the result.
/// Scalar-only exports without an arena trap on faults (including overflow
/// and exhaustion of their private 4096-slot stack arena).
pub struct ExportSpec<'a> {
    pub name: &'a str,
    pub root: &'a Expr,
    pub params: &'a [AbiType],
    pub result: AbiType,
    pub arena: bool,
}

#[derive(Debug)]
pub struct C99Module {
    pub implementation: String,
    pub header: String,
}

impl AbiType {
    fn c(self) -> &'static str {
        match self {
            Self::U64 => "uint64_t",
            Self::Bool => "bool",
            Self::Value => "Value",
        }
    }

    fn check(self, env: &Env, ty: &Expr, arena: bool) -> Result<()> {
        match (self, &**ty) {
            (Self::U64, Nat) => Ok(()),
            (Self::Bool, Const(id, _)) if boolean(env, *id) => Ok(()),
            (Self::Value, Sigma(..)) if arena => Ok(()),
            (Self::Value, _)
                if arena
                    && matches!(&**ty.spine().0, Const(i, _)
                if matches!(env.decl(*i)?.kind, Kind::Ind)) =>
            {
                Ok(())
            }
            _ => Err(Error::Unsupported("C ABI type")),
        }
    }
}

// A standalone block has the type, both constructors, then its recursor.
// With no parameters the two minor slots are 1 and 2.
fn boolean(env: &Env, id: u32) -> bool {
    matches!(env.decl(id), Ok(e) if matches!(e.kind, Kind::Ind))
        && (1..=2).all(|offset| {
            matches!(env.decl(id + offset), Ok(e) if matches!(&e.kind,
                Kind::Ctor { rec, minor, fields } if *rec == id + 3
                    && *minor == offset as usize && fields.is_empty()))
        })
}

fn valid_name(name: &str) -> bool {
    const RESERVED: &str = "auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while bool true false size_t ptrdiff_t wchar_t Value Slot Arena Code UNIT NAT DATA PAIR CLOSURE THUNK COREC OK BAD_VALUE NO_SPACE OVERFLOW DEPTH_LIMIT NULL offsetof enter apply reserve
        k1_trap k1_force k1_field k1_proj k1_fold k1_iter";
    name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && !RESERVED.split_whitespace().any(|s| s == name)
        && ![
            "k1_entry_",
            "K1_",
            "fn_",
            "resume_",
            "arm_",
            "INT",
            "UINT",
            "SIZE_",
            "PTRDIFF_",
            "WCHAR_",
            "WINT_",
            "SIG_ATOMIC_",
        ]
        .iter()
        .any(|prefix| name.starts_with(prefix))
        && !(name.ends_with("_t") && (name.starts_with("int") || name.starts_with("uint")))
}

/// Emit a freestanding translation unit and its C99 declarations. Compile
/// using the target C compiler's default calling convention (System V on
/// x86-64 Linux). Only the requested symbols have external linkage.
///
/// ```
/// use heather_k1::{Env, Node::*};
/// use heather_k1_codegen::{AbiType::U64, ExportSpec, emit_c99_module};
///
/// let inc = Lam(Nat.expr(), Succ(Var(0).expr()).expr()).expr();
/// let module = emit_c99_module(&Env::default(), &[ExportSpec {
///     name: "k1_inc", root: &inc, params: &[U64], result: U64, arena: false,
/// }]).unwrap();
/// assert!(module.header.contains("uint64_t k1_inc(uint64_t x0);"));
/// ```
pub fn emit_c99_module(env: &Env, specs: &[ExportSpec<'_>]) -> Result<C99Module> {
    if specs.is_empty() {
        return Err(Error::Unsupported("empty C module"));
    }
    let runtime = super::RUNTIME;
    let mut header = String::from("#include <stdbool.h>\n#include <stdint.h>\n");
    if specs.iter().any(|s| s.arena) {
        header.push_str(include_str!("../runtime.h"));
    }
    let mut emitter = Emitter {
        out: format!("#include <stdbool.h>\n{runtime}"),
        next: 0,
        globals: Default::default(),
    };
    let mut names = HashSet::new();
    for (index, spec) in specs.iter().enumerate() {
        if !valid_name(spec.name) || !names.insert(spec.name) {
            return Err(Error::Unsupported("C export name"));
        }
        let mut ctx = Vec::new();
        let mut ty = env.infer(0, spec.root, BUDGET)?;
        let mut args = Vec::new();
        if spec.arena {
            args.push("Arena *a".into());
        }
        for (i, param) in spec.params.iter().enumerate() {
            let head = env.whnf_in(0, &ctx, &ty, BUDGET)?;
            let Pi(domain, result) = &*head else {
                return Err(Error::Unsupported("C arity"));
            };
            param.check(env, &env.whnf_in(0, &ctx, domain, BUDGET)?, spec.arena)?;
            ctx.push(domain.clone());
            ty = result.clone();
            args.push(format!("{} x{i}", param.c()));
        }
        spec.result
            .check(env, &env.whnf_in(0, &ctx, &ty, BUDGET)?, spec.arena)?;
        if args.is_empty() {
            args.push("void".into());
        }
        let signature = format!("{} {}({})", spec.result.c(), spec.name, args.join(", "));
        if !spec.arena {
            header.push_str(
                "/* Traps on arithmetic overflow or resource exhaustion (4096 slots). */\n",
            );
        }
        writeln!(header, "{signature};").unwrap();
        let entry = format!("k1_entry_{index}");
        emitter.program(Some(&entry), &erase(env, spec.root)?);
        let out = &mut emitter.out;
        writeln!(out, "\n{signature} {{").unwrap();
        if !spec.arena {
            out.push_str("    Slot slots[4096];\n    Arena scratch = {slots, 4096, OK};\n    Arena *a = &scratch;\n");
        }
        writeln!(
            out,
            "    Value v = a->fault ? (Value){{0}} : {entry}(a, NULL, {FRAME_LIMIT});"
        )
        .unwrap();
        for (i, param) in spec.params.iter().enumerate() {
            let x = match param {
                AbiType::U64 => format!("(Value){{.kind=NAT, .number=x{i}}}"),
                AbiType::Bool => format!("(Value){{.kind=DATA, .number=1u + x{i}}}"),
                AbiType::Value => format!("x{i}"),
            };
            writeln!(out, "    v = apply(a, v, {x}, {FRAME_LIMIT});").unwrap();
        }
        let result = match spec.result {
            AbiType::U64 => {
                out.push_str("    if (!a->fault && v.kind != NAT) a->fault = BAD_VALUE;\n");
                "v.number"
            }
            AbiType::Bool => {
                out.push_str("    if (!a->fault && (v.kind != DATA || v.number < 1 || v.number > 2)) a->fault = BAD_VALUE;\n");
                "v.number == 2"
            }
            AbiType::Value => "v",
        };
        if spec.arena {
            let zero = if spec.result == AbiType::Value {
                "(Value){0}"
            } else {
                "0"
            };
            writeln!(out, "    if (a->fault) return {zero};").unwrap();
        } else {
            out.push_str("    if (a->fault) __builtin_trap();\n");
        }
        writeln!(out, "    return {result};\n}}").unwrap();
    }
    Ok(C99Module {
        implementation: emitter.out,
        header,
    })
}
