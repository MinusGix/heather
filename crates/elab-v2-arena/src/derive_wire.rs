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
#[derive(Clone, Default)]
pub(super) struct Prefix {
    /// By first slot, in order.
    pub(super) pending: Vec<(u32, Checked)>,
    indexed: usize,
    blocks: HashMap<u32, usize>,
    replayed: usize,
    env: k::Env,
}

impl Prefix {
    fn index(&mut self) {
        for (i, (slot, d)) in self.pending.iter().enumerate().skip(self.indexed) {
            if let Checked::Block(_) = d { self.blocks.insert(*slot, i); }
        }
        self.indexed = self.pending.len();
    }

    pub(super) fn append(&mut self, mut slot: u32, batch: &mut Vec<Checked>) {
        for d in batch.drain(..) {
            let next = slot + d.width() as u32;
            self.pending.push((slot, d));
            slot = next;
        }
    }

    pub(super) fn insert(&mut self, slot: u32, d: Checked) {
        let i = self.pending.partition_point(|p| p.0 < slot);
        self.pending.insert(i, (slot, d));
    }
}

impl Module {
    fn sync_prefix(&mut self, end: usize) -> Result<()> {
        while self.derivations.replayed < end {
            let (slot, d) = &self.derivations.pending[self.derivations.replayed];
            let decl = self.reference_input(d, self.arity(*slot))
                .map_err(|e| error(e.into()))?;
            self.derivations.env.add(&decl, 100_000_000).map_err(|e| error(e.into()))?;
            self.derivations.replayed += 1;
        }
        Ok(())
    }

    pub(super) fn generate(&mut self, mut req: Request, accept: &mut impl FnMut(Checked)) -> Result<()> {
        let target = self.resolve_global(&req.target, "unknown derivation target")?;
        req.target = self.families.get(&target).ok_or("expected inductive target")?.owner.clone();
        let name = req.name();
        self.fresh(&name)?;
        self.derivations.index();
        let &index = self.derivations.blocks.get(&target).ok_or("expected single inductive family")?;
        let d = &self.derivations.pending[index].1;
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
        let (id, decl) = match derive(self.db.get_mut(), input, GAS) {
            Err(builder::Error::UnsupportedField) => {
                // Fields can only reference globals preceding their block.
                self.sync_prefix(index)?;
                let input = builder::ArenaTarget {
                    id: target, block: &block, prefix: Some(&self.derivations.env),
                };
                derive(self.db.get_mut(), input, GAS)
            }
            result => result,
        }.map_err(error)?;
        self.record_params(id..id + 1, univ_params);
        self.count = id as usize + 1;
        if let Decl::Def(_, body) = decl { self.unfolds(id, body); }
        self.register(&name, id, vec![]);
        self.delta.entries.push(registry::RegistryRow {
            table: format!("derive::{}", req.kind), head: req.target,
            decl_id: id, priority: 0, payload_hash,
        });
        accept(Checked::Term(CheckedTerm { decl, univ_params }));
        Ok(())
    }
}
