//! K1 v2. Little endian, u32 counts and backward node IDs, u8 tags.
//! Magic, flat node table, declaration vector. Only source declarations
//! cross this boundary. Use [replay] to reconstruct trusted rules.
use crate::hash::HashMap;
use super::*;
use crate::nesting;

struct Writer {
    data: Vec<u8>,
    nodes: Vec<u8>,
    /// Terms by address, and by what was written for them. Two equal terms from different places are
    /// found by the second, without a comparison of all their parts.
    seen: HashMap<*const Node, (u32, usize)>,
    ids: HashMap<Vec<u8>, u32>,
    depth: usize,
    nesting: usize,
}
/// Aggregate budgets for one file. Vector elements include offsets and declarations.
/// Fuel is shared by all declarations during replay.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub nodes: u32,
    pub elements: u32,
    pub offsets: u32,
    pub declarations: u32,
    pub fuel: u64,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            // The checker in lib/k1 has the same limits for elements and offsets.
            nodes: 1_000_000,
            elements: 2_000_000,
            offsets: 1_000_000,
            declarations: 100_000,
            fuel: 100_000_000,
        }
    }
}
struct Reader<'a> {
    limits: Limits,
    data: &'a [u8],
    nodes: Vec<(Expr, usize)>,
    depth: usize,
}
trait Codec: Sized {
    fn write(&self, w: &mut Writer) -> Result<()>;
    fn read(r: &mut Reader<'_>) -> Result<Self>;
}

macro_rules! integer {
    ($($t:ty),*) => {$(
        impl Codec for $t {
            fn write(&self, w: &mut Writer) -> Result<()> {
                w.data.extend(self.to_le_bytes());
                Ok(())
            }
            fn read(r: &mut Reader<'_>) -> Result<Self> {
                let (bytes, rest) = r.data.split_at_checked(size_of::<Self>()).ok_or(Error::Wire)?;
                r.data = rest;
                Ok(Self::from_le_bytes(bytes.try_into().unwrap()))
            }
        }
    )*}
}
integer!(u8, u16, u32, u64);
impl Codec for bool {
    fn write(&self, w: &mut Writer) -> Result<()> {
        (*self as u8).write(w)
    }
    fn read(r: &mut Reader<'_>) -> Result<Self> {
        match u8::read(r)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Error::Wire),
        }
    }
}
fn write_slice<T: Codec>(xs: &[T], w: &mut Writer) -> Result<()> {
    u32::try_from(xs.len()).map_err(|_| Error::Wire)?.write(w)?;
    for x in xs {
        x.write(w)?
    }
    Ok(())
}
impl<T: Codec> Codec for Vec<T> {
    fn write(&self, w: &mut Writer) -> Result<()> {
        write_slice(self, w)
    }
    fn read(r: &mut Reader<'_>) -> Result<Self> {
        let n = u32::read(r)?;
        r.limits.elements = r.limits.elements.checked_sub(n).ok_or(Error::Wire)?;
        let mut out = vec![];
        for _ in 0..n {
            out.push(T::read(r)?)
        }
        Ok(out)
    }
}
impl Codec for (u16, u64) {
    fn write(&self, w: &mut Writer) -> Result<()> {
        self.0.write(w)?;
        self.1.write(w)
    }
    fn read(r: &mut Reader<'_>) -> Result<Self> {
        r.limits.offsets = r.limits.offsets.checked_sub(1).ok_or(Error::Wire)?;
        Ok((u16::read(r)?, u64::read(r)?))
    }
}
impl Codec for L {
    fn write(&self, w: &mut Writer) -> Result<()> {
        self.constant.write(w)?;
        self.params.write(w)
    }
    fn read(r: &mut Reader<'_>) -> Result<Self> {
        let l = L {
            constant: u64::read(r)?,
            params: Vec::read(r)?,
        };
        l.validate(u16::MAX)?;
        Ok(l)
    }
}

impl Codec for Expr {
    fn write(&self, w: &mut Writer) -> Result<()> {
        let (id, depth) = if let Some(&pair) = w.seen.get(&(&**self as *const Node)) {
            pair
        } else {
            let outer = std::mem::take(&mut w.data);
            let previous = std::mem::replace(&mut w.depth, 1);
            if w.nesting >= nesting::limit() {
                return Err(Error::Depth);
            }
            w.nesting += 1;
            (**self).write(w)?;
            w.nesting -= 1;
            let depth = std::mem::replace(&mut w.depth, previous);
            if depth > nesting::limit() {
                return Err(Error::Wire);
            }
            let node = std::mem::replace(&mut w.data, outer);
            let next = w.ids.len().try_into().map_err(|_| Error::Wire)?;
            let id = match w.ids.get(&node) {
                Some(&id) => id,
                None => {
                    w.nodes.extend(&node);
                    w.ids.insert(node, next);
                    next
                }
            };
            w.seen.insert(&**self, (id, depth));
            (id, depth)
        };
        w.depth = w.depth.max(depth + 1);
        id.write(w)
    }
    fn read(r: &mut Reader<'_>) -> Result<Self> {
        let id = u32::read(r)?;
        let (e, d) = r.nodes.get(id as usize).ok_or(Error::Wire)?;
        r.depth = r.depth.max(d + 1);
        Ok(e.clone())
    }
}

// Keep the two directions of the format in sync. Field types are inferred
// from the enum, and adding a variant requires assigning it a tag here.
macro_rules! nodes {
    ($($tag:literal => $name:ident $(($($field:ident),+))?),+ $(,)?) => {
        impl Codec for Node {
            fn write(&self, w: &mut Writer) -> Result<()> {
                match self {
                    $(Self::$name $(($($field),+))? => {
                        ($tag as u8).write(w)?;
                        $($($field.write(w)?;)+)?
                    })+
                }
                Ok(())
            }
            fn read(r: &mut Reader<'_>) -> Result<Self> {
                Ok(match u8::read(r)? {
                    $($tag => {
                        $($(let $field = Codec::read(r)?;)+)?
                        Self::$name $(($($field),+))?
                    },)+
                    _ => return Err(Error::Wire)
                })
            }
        }
    }
}
nodes! {
    0 => Var(i), 1 => Const(i,l), 2 => Sort(l), 3 => Pi(a,b), 4 => Lam(a,b), 5 => App(a,b),
    6 => Sigma(a,b), 7 => Pair(t,a,b), 8 => Fst(p), 9 => Snd(p), 10 => Unit(l), 11 => Triv(l),
    12 => Empty(l), 13 => ElimEmpty(m,t), 14 => Id(t,a,b), 15 => Refl(t,x), 16 => J(m,b,p),
    17 => SEq(t,a,b), 18 => SRefl(t,x), 19 => SEmpty(l), 20 => ElimSEmpty(m,t),
    21 => Squash(t), 22 => MkSquash(t,x), 23 => ElimSquash(m,b,p), 24 => UnsquashEmpty(t),
    25 => Nat,26 => Zero,27 => Succ(t), 28 => NatLit(n), 29 => ElimNat(m,b,s,t),
    30 => NatBig(n)
}
macro_rules! record {
    ($name:ident { $($field:ident),+ }) => {
        impl Codec for $name {
            fn write(&self, w: &mut Writer) -> Result<()> {
                $(self.$field.write(w)?;)+
                Ok(())
            }
            fn read(r: &mut Reader<'_>) -> Result<Self> {
                Ok(Self { $($field: Codec::read(r)?),+ })
            }
        }
    }
}
record!(IndBlock {
    univ_params,
    eta,
    params,
    members
});
record!(IndDecl {
    indices,
    sort,
    ctors
});
record!(CtorDecl {
    fields,
    result_indices
});
record!(CoIndDecl {
    univ_params,
    params,
    indices,
    sort,
    fields
});

impl Codec for FieldDecl {
    fn write(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Plain(t) => {
                0u8.write(w)?;
                t.write(w)
            }
            Self::Rec {
                member,
                tele,
                indices,
            } => {
                1u8.write(w)?;
                member.write(w)?;
                tele.write(w)?;
                indices.write(w)
            }
        }
    }
    fn read(r: &mut Reader<'_>) -> Result<Self> {
        Ok(match u8::read(r)? {
            0 => Self::Plain(Expr::read(r)?),
            1 => Self::Rec {
                member: u16::read(r)?,
                tele: Vec::read(r)?,
                indices: Vec::read(r)?,
            },
            _ => return Err(Error::Wire),
        })
    }
}
impl Codec for Decl {
    fn write(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Axiom { univ_params, ty } => {
                0u8.write(w)?;
                univ_params.write(w)?;
                ty.write(w)
            }
            Self::Def {
                univ_params,
                ty,
                body,
                reducible,
            } => {
                1u8.write(w)?;
                univ_params.write(w)?;
                ty.write(w)?;
                body.write(w)?;
                reducible.write(w)
            }
            Self::IndBlock(b) => {
                2u8.write(w)?;
                b.write(w)
            }
            Self::CoInd(b) => {
                3u8.write(w)?;
                b.write(w)
            }
        }
    }
    fn read(r: &mut Reader<'_>) -> Result<Self> {
        r.limits.declarations = r.limits.declarations.checked_sub(1).ok_or(Error::Wire)?;
        Ok(match u8::read(r)? {
            0 => Self::Axiom {
                univ_params: u16::read(r)?,
                ty: Expr::read(r)?,
            },
            1 => Self::Def {
                univ_params: u16::read(r)?,
                ty: Expr::read(r)?,
                body: Expr::read(r)?,
                reducible: bool::read(r)?,
            },
            2 => Self::IndBlock(IndBlock::read(r)?),
            3 => Self::CoInd(CoIndDecl::read(r)?),
            _ => return Err(Error::Wire),
        })
    }
}

const MAGIC: &[u8] = b"K1\0\x02";
pub fn encode(decls: &[Decl]) -> Result<Vec<u8>> {
    let mut w = Writer {
        data: vec![],
        nodes: vec![],
        seen: HashMap::default(),
        ids: HashMap::default(),
        nesting: 0,
        depth: 0,
    };
    write_slice(decls, &mut w)?;
    let mut bytes = MAGIC.to_vec();
    bytes.extend(
        u32::try_from(w.ids.len())
            .map_err(|_| Error::Wire)?
            .to_le_bytes(),
    );
    bytes.extend(w.nodes);
    bytes.extend(w.data);
    Ok(bytes)
}
/// Parse under default structural limits. The result remains untrusted,
/// including universe arities, positivity and typing. Use [replay] to check it.
pub fn decode(bytes: &[u8]) -> Result<Vec<Decl>> {
    decode_within(bytes, Limits::default())
}

/// Check the entire file in order, returning no partial environment on error.
/// Explicit axioms remain assumptions.
pub fn replay(bytes: &[u8], limits: Limits) -> Result<Env> {
    let mut env = Env::default();
    let mut fuel = limits.fuel;
    for decl in decode_within(bytes, limits)? {
        env.add_metered(&decl, &mut fuel)?;
    }
    Ok(env)
}

/// [decode] under other limits.
pub fn decode_within(bytes: &[u8], limits: Limits) -> Result<Vec<Decl>> {
    let mut r = Reader {
        limits,
        data: bytes.strip_prefix(MAGIC).ok_or(Error::Wire)?,
        nodes: vec![],
        depth: 0,
    };
    let count = u32::read(&mut r)?;
    if count > limits.nodes {
        return Err(Error::Wire);
    }
    for _ in 0..count {
        r.depth = 1;
        let node = Node::read(&mut r)?;
        // Each number has one spelling, also where no declaration refers to it.
        let odd = matches!(&node, Node::NatBig(n) if n.len() < 2 || n.last() == Some(&0));
        if odd || r.depth > nesting::limit() {
            return Err(Error::Wire);
        }
        r.nodes.push((node.expr(), r.depth));
    }
    let decls = Vec::read(&mut r)?;
    if !r.data.is_empty() {
        return Err(Error::Wire);
    }
    Ok(decls)
}
