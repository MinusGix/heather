//! Typed generator requests shared with the module schema reader.
use super::*;
use heather_k1_derive as builder;

#[derive(Debug)]
pub struct Request {
    pub target: String,
    pub kind: &'static str,
}

impl Request {
    pub fn name(&self) -> String { format!("{}::{}", self.target, self.kind) }
}

pub fn request(ast: &s::Ast<'_>, root: s::DeclId) -> Result<Option<Request>> {
    let Item::Axiom(h, t) = &ast[root].kind.item else { return Ok(None) };
    if !ast.syntax.iter().any(|form| matches!(form,
        s::Surface::Generate(id) | s::Surface::GeneratorCall(id) if *id == root))
    { return Ok(None) }
    let kind = match ast[h.name.kind] {
        "decidable_eq" => "decidable_eq",
        "ext" => "ext",
        _ => return Err("unknown generator".into()),
    };
    let X::Path(path) = &ast[strip_wrappers(ast, *t)].kind else {
        return Err("expected one inductive name".into())
    };
    let target = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
    Ok(Some(Request { target, kind }))
}

// Keep the builder's normalized u64 in little-endian form in the fixed-size row.
pub fn payload(block: &k::IndBlock) -> Result<[u8; 32]> {
    let mut hash = [0; 32];
    hash[..8].copy_from_slice(&builder::target_type_hash(block).map_err(error)?.to_le_bytes());
    Ok(hash)
}

fn error(e: builder::Error) -> Box<Error> {
    let detail = format!(" ({e:?})");
    let large = matches!(e, builder::Error::TooLarge);
    let mut err = match e {
        builder::Error::Kernel(k) => Error::kernel(k, "derivation failed"),
        _ => Box::new(Error::from("derivation failed")),
    };
    err.resource |= large;
    err.message.push_str(&detail);
    err
}

// Index the original accepted blocks without materializing generated terms.
// A reference prefix is needed only for field types requiring normalization.
#[derive(Default)]
pub(super) struct Prefix {
    pub(super) pending: Vec<Checked>,
    indexed: usize,
    slots: u32,
    blocks: HashMap<u32, usize>,
    replayed: usize,
    env: k::Env,
}

impl Prefix {
    fn index(&mut self) {
        for (i, d) in self.pending.iter().enumerate().skip(self.indexed) {
            self.slots += match d {
                Checked::Term(_) => 1,
                Checked::Coind(b) => 2 + b.fields.len() as u32,
                Checked::Block(b) => {
                    self.blocks.insert(self.slots, i);
                    if b.eta { 2 + b.members[0].ctors[0].fields.len() as u32 } else { b.members.iter().map(|m| 2 + m.ctors.len() as u32).sum() }
                }
            };
        }
        self.indexed = self.pending.len();
    }
}

impl Module {
    fn sync_prefix(&mut self, end: usize) -> Result<()> {
        while self.derivations.replayed < end {
            let d = &self.derivations.pending[self.derivations.replayed];
            let decl = self.reference_input(d, self.arity(self.derivations.env.len() as u32))
                .map_err(|e| error(e.into()))?;
            self.derivations.env.add(&decl, 100_000_000).map_err(|e| error(e.into()))?;
            self.derivations.replayed += 1;
        }
        Ok(())
    }

    pub(super) fn generate(&mut self, mut req: Request, accept: &mut impl FnMut(Checked)) -> Result<()> {
        let target = self.lookup(&req.target).ok_or("unknown derivation target")?;
        req.target = self.families.get(&target).ok_or("expected inductive target")?.owner.clone();
        let name = req.name();
        ensure(self.names.get(&name).is_none(), "duplicate generated name")?;
        self.derivations.index();
        let &index = self.derivations.blocks.get(&target).ok_or("expected single inductive family")?;
        let d = &self.derivations.pending[index];
        let k::Decl::IndBlock(block) = self.reference_input(d, self.arity(target))
            .map_err(|e| error(e.into()))? else { return Err("expected inductive target".into()) };
        let payload_hash = payload(&block)?;
        let univ_params = block.univ_params;
        let derive = if req.kind == "ext" {
            builder::derive_ext_arena
        } else {
            builder::derive_decidable_eq_arena
        };
        let input = builder::ArenaTarget { id: target, block: &block, prefix: None };
        let (id, decl) = match derive(&mut self.db, input, GAS) {
            Err(builder::Error::UnsupportedField) => {
                // Fields can only reference globals preceding their block.
                self.sync_prefix(index)?;
                let input = builder::ArenaTarget {
                    id: target, block: &block, prefix: Some(&self.derivations.env),
                };
                derive(&mut self.db, input, GAS)
            }
            result => result,
        }.map_err(error)?;
        self.record_params(id..id + 1, univ_params);
        self.count = id as usize + 1;
        if let Decl::Def(_, body) = decl {
            self.definitions.resize(id as usize, None);
            self.definitions.push(Some(body));
        }
        self.register(&name, id, vec![]);
        self.delta.entries.push(registry::RegistryRow {
            table: format!("derive::{}", req.kind), head: req.target,
            decl_id: id, priority: 0, payload_hash,
        });
        accept(Checked::Term(CheckedTerm { decl, univ_params }));
        Ok(())
    }
}
