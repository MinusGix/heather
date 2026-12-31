//! A single wire declaration publishes a contiguous range of constants.
use super::*;
use k1_arena::{Arena, ExprId, check as flat};
use std::ops::Range;

pub(super) const IND: u8 = 3;
pub(super) const COIND: u8 = 4;
pub(super) const GENERATED: u8 = 5;

// Mirror elab-v2-arena's publication order. Generated eliminators and observations
// need stable qualified names even though they are accessed via syntax.
pub(super) fn names(ast: &s::Ast<'_>, id: s::DeclId) -> Result<(u8, Vec<String>)> {
    let roots = match &ast[id].kind.item {
        Item::Struct(h, _, fields) => {
            let owner = ast[h.name.kind];
            let mut names = vec![owner.to_owned(), format!("{owner}::mk")];
            names.extend(heather_elab_v2_arena::parents(ast, h).iter()
                .map(|(sym, _)| format!("{owner}::{}", ast[*sym])));
            names.extend(fields.iter().map(|f| format!("{owner}::{}", ast[f.kind.name.kind])));
            return Ok((IND, names))
        }
        Item::Coinductive(h, _, fields) => {
            let owner = ast[h.name.kind];
            let mut names = vec![owner.to_owned()];
            names.extend(fields.iter().map(|f| format!("{owner}::{}", ast[f.kind.name.kind])));
            names.push(format!("{owner}::corec"));
            return Ok((COIND, names))
        }
        Item::Mutual(ds) => ds.as_slice(),
        _ => std::slice::from_ref(&id),
    };
    let mut families = Vec::new();
    let mut ctors = Vec::new();
    for &member in roots {
        let h = match &ast[member].kind.item {
            Item::Inductive(h, _, cs) => {
                ctors.extend(cs.iter().map(|c| {
                    let name = ast[c.kind.name.kind];
                    if ast.shares_name(c.kind.name) { format!("{}::{name}", ast[h.name.kind]) } else { name.to_owned() }
                }));
                h
            }
            Item::Struct(h, ..) => {
                ctors.push(format!("{}::mk", ast[h.name.kind]));
                h
            }
            _ => return Err(invalid("expected inductive member")),
        };
        families.push(ast[h.name.kind].to_owned());
    }
    ctors.extend(families.iter().map(|name| format!("{name}::rec")));
    families.extend(ctors);
    Ok((IND, families))
}

pub(super) fn layout(d: &Decl) -> Option<(u8, usize)> {
    match d {
        Decl::IndBlock(b) if b.eta => Some((IND, 2 + b.members.first()?.ctors.first()?.fields.len())),
        Decl::IndBlock(b) => Some((IND, b.members.iter().map(|m| 2 + m.ctors.len()).sum())),
        Decl::CoInd(b) => Some((COIND, 2 + b.fields.len())),
        _ => None,
    }
}

// The trailing recursors or corecursor take one extra universe for
// the motive or state. Count slots remaining including the current one.
pub(super) fn arities(d: &Decl) -> Result<impl Fn(usize) -> Result<u16> + use<>> {
    let (params, extra) = match d {
        Decl::IndBlock(b) => (b.univ_params, if b.eta { 0 } else { b.members.len() }),
        Decl::CoInd(b) => (b.univ_params, 1),
        _ => return Err(invalid("block")),
    };
    Ok(move |remaining| params.checked_add(u16::from(remaining <= extra))
        .ok_or_else(|| invalid("universe overflow")))
}

// Only global references inside expressions move. Recursive member numbers
// and de Bruijn indices are relative to the block and its telescopes.
pub(super) fn map(d: &Decl, mut f: impl FnMut(&Expr) -> Result<Expr>) -> Result<Decl> {
    let mut d = d.clone();
    let mut terms = |xs: &mut [Expr]| -> Result<()> {
        for e in xs { *e = f(e)? }
        Ok(())
    };
    fn fields(xs: &mut [k::FieldDecl], terms: &mut impl FnMut(&mut [Expr]) -> Result<()>) -> Result<()> {
        for x in xs {
            match x {
                k::FieldDecl::Plain(t) => terms(std::slice::from_mut(t))?,
                k::FieldDecl::Rec { tele, indices, .. } => { terms(tele)?; terms(indices)? }
            }
        }
        Ok(())
    }
    match &mut d {
        Decl::IndBlock(b) => {
            terms(&mut b.params)?;
            for m in &mut b.members {
                terms(&mut m.indices)?;
                for c in &mut m.ctors {
                    fields(&mut c.fields, &mut terms)?;
                    terms(&mut c.result_indices)?;
                }
            }
        }
        Decl::CoInd(b) => {
            terms(&mut b.params)?;
            terms(&mut b.indices)?;
            fields(&mut b.fields, &mut terms)?;
        }
        _ => return Err(invalid("expected nominal block")),
    }
    Ok(d)
}

pub(super) fn visit_exprs(d: &Decl, mut f: impl FnMut(&Expr)) -> Result<()> {
    fn fields(xs: &[k::FieldDecl], f: &mut impl FnMut(&Expr)) {
        for x in xs {
            match x {
                k::FieldDecl::Plain(t) => f(t),
                k::FieldDecl::Rec { tele, indices, .. } => {
                    for e in tele { f(e) }
                    for e in indices { f(e) }
                }
            }
        }
    }
    match d {
        Decl::IndBlock(b) => {
            for e in &b.params { f(e) }
            for m in &b.members {
                for e in &m.indices { f(e) }
                for c in &m.ctors {
                    fields(&c.fields, &mut f);
                    for e in &c.result_indices { f(e) }
                }
            }
        }
        Decl::CoInd(b) => {
            for e in &b.params { f(e) }
            for e in &b.indices { f(e) }
            fields(&b.fields, &mut f);
        }
        _ => return Err(invalid("expected nominal block")),
    }
    Ok(())
}

pub(super) fn add(db: &mut Arena, d: &Decl, fuel: u64) -> Result<Range<u32>> {
    match prepare(db, d)? {
        Block::Ind(block) => db.add_ind(&block, fuel),
        Block::Coind(block) => db.add_coind(&block, fuel),
    }.map_err(invalid)
}

pub(super) enum Block {
    Ind(flat::IndBlock),
    Coind(flat::CoIndDecl),
}

// Import the domains without publishing the block. The ordinary linker
// publishes immediately. A client edit checks all blocks in one transaction.
pub(super) fn prepare(db: &mut Arena, d: &Decl) -> Result<Block> {
    fn terms(db: &mut Arena, xs: &[Expr]) -> Result<Vec<ExprId>> {
        xs.iter().map(|e| db.import(e).map_err(invalid)).collect()
    }
    fn fields(db: &mut Arena, xs: &[k::FieldDecl]) -> Result<Vec<flat::FieldDecl>> {
        xs.iter().map(|x| Ok(match x {
            k::FieldDecl::Plain(t) => flat::FieldDecl::Plain(db.import(t).map_err(invalid)?),
            k::FieldDecl::Rec { member, tele, indices } => flat::FieldDecl::Rec {
                member: *member, tele: terms(db, tele)?, indices: terms(db, indices)?,
            },
        })).collect()
    }
    match d {
        Decl::IndBlock(b) => {
            let mut members = Vec::new();
            for m in &b.members {
                let mut ctors = Vec::new();
                for c in &m.ctors {
                    ctors.push(flat::CtorDecl { fields: fields(db, &c.fields)?,
                        result_indices: terms(db, &c.result_indices)? });
                }
                members.push(flat::IndDecl { indices: terms(db, &m.indices)?, sort: m.sort.clone(), ctors });
            }
            let block = flat::IndBlock { eta: b.eta, univ_params: b.univ_params, params: terms(db, &b.params)?, members };
            Ok(Block::Ind(block))
        }
        Decl::CoInd(b) => {
            let block = flat::CoIndDecl { univ_params: b.univ_params, params: terms(db, &b.params)?,
                indices: terms(db, &b.indices)?, sort: b.sort.clone(), fields: fields(db, &b.fields)? };
            Ok(Block::Coind(block))
        }
        _ => Err(invalid("expected nominal block")),
    }
}
