//! Closed subset decoder and straight-line loop transactions.
//! A decode leaf returns BOTH its encoding (prepended to the continuation)
//! and its transition. K1 checks the former against the unconsumed stream
//! before the latter can be used. There is no instruction-tag input.
use super::*;
use Kernel::*;

const AX: usize = 0;
const CX: usize = 1;
const DX: usize = 2;
const SI: usize = 3;
const DI: usize = 4;
const R8: usize = 5;
const R9: usize = 6;
const R10: usize = 7;
const NC: usize = 8; // complement of carry
const ZF: usize = 9;
const TAKEN: usize = 10;
const ADDR: usize = 11;
const DATA: usize = 12;
const PREV_ADDR: usize = 13;
const PREV_DATA: usize = 14;
const BE: usize = 15;
const NZ: usize = 16;
const N: usize = 17;
type File = [Expr; N];

fn lit(n: u64) -> Expr {
    NatLit(n).expr()
}
fn mem() -> Expr {
    pi(Nat.expr(), Nat.expr())
}
fn tuple_type(n: usize) -> Expr {
    if n == 1 {
        return Nat.expr();
    }
    Sigma(tuple_type(n / 2), tuple_type(n - n / 2)).expr()
}
fn tuple(xs: &[Expr]) -> Expr {
    if xs.len() == 1 {
        return xs[0].clone();
    }
    let (a, b) = xs.split_at(xs.len() / 2);
    Pair(tuple_type(xs.len()), tuple(a), tuple(b)).expr()
}
fn get(s: Expr, i: usize) -> Expr {
    component(s, i, N)
}
fn component(mut s: Expr, mut i: usize, mut n: usize) -> Expr {
    while n > 1 {
        if i < n / 2 {
            s = Fst(s).expr();
            n /= 2;
        } else {
            s = Snd(s).expr();
            i -= n / 2;
            n -= n / 2;
        }
    }
    s
}
fn minus(mut x: Expr, n: usize) -> Expr {
    for _ in 0..n {
        x = ElimNat(fun(Nat.expr()), Zero.expr(), fun(fun(v(1))), x).expr();
    }
    x
}
fn indexed(base: Expr, index: Expr) -> Expr {
    add(base, product(lit(8), index))
}
fn store(r: &mut File, addr: Expr, data: Expr) {
    r[PREV_ADDR] = r[ADDR].clone();
    r[PREV_DATA] = r[DATA].clone();
    r[ADDR] = addr;
    r[DATA] = data;
}
fn cmp(r: &mut File, a: Expr, b: Expr) {
    r[NC] = compare(b.clone(), a.clone(), false);
    r[BE] = compare(a.clone(), b.clone(), false);
    r[ZF] = compare(a, b, true);
    r[NZ] = choose(r[ZF].clone(), lit(0), lit(1));
}

// Only live flags are modeled. A store appends to the transaction log.
// No instruction in the grammar reads memory after a store in its block.
fn transition(ins: &str, r: File) -> Check<File> {
    execute(ins, r, |addr| v(1).app(addr))
}

fn execute(ins: &str, mut r: File, load: impl Fn(Expr) -> Expr) -> Check<File> {
    let [ax, cx, dx, si, di, r8, r9, r10, nc, zf, ..] = r.clone();
    match ins {
        "488b0f" => r[CX] = load(di),
        "488b17" => r[DX] = load(di),
        "4c8b07" => r[R8] = load(di),
        "4c8b02" => r[R8] = load(dx),
        "488b0cc2" => r[CX] = load(indexed(dx, ax)),
        "498b34d1" => r[SI] = load(indexed(r9, dx)),
        "498b14c0" => r[DX] = load(indexed(r8, ax)),
        "488917" => store(&mut r, di, dx),
        "48c70700000000" => store(&mut r, di, lit(0)),
        "48890cc7" => store(&mut r, indexed(di, ax), cx),
        "48894ff8" => store(&mut r, minus(di, 8), cx),
        "488957f8" => store(&mut r, minus(di, 8), dx),
        "4c8947f8" => store(&mut r, minus(di, 8), r8),
        "48894a08" => store(&mut r, add(dx, lit(8)), cx),
        "480117" => store(&mut r, di.clone(), add(load(di), dx)),
        "480134d1" => {
            let p = indexed(cx, dx);
            store(&mut r, p.clone(), add(load(p), si));
        }
        "480304f7" => r[AX] = add(ax, load(indexed(di, si))),
        "4801d6" => r[SI] = add(si, dx),
        "480fafca" => r[CX] = product(cx, dx),
        "480fafd2" => r[DX] = product(dx.clone(), dx),
        "490faff2" => r[SI] = product(r10, si),
        "490faf14c1" => r[DX] = product(dx, load(indexed(r9, ax))),
        "4883c708" => r[DI] = add(di, lit(8)),
        "4883ea08" => r[DX] = minus(dx, 8),
        "4883ee01" => r[SI] = minus(si, 1),
        "4883c001" => r[AX] = Succ(ax).expr(),
        "4883c201" => r[DX] = Succ(dx).expr(),
        "4839cf" => cmp(&mut r, di, cx),
        "4839c6" => cmp(&mut r, si, ax),
        "4839c7" => cmp(&mut r, di, ax),
        "4839d7" => cmp(&mut r, di, dx),
        "4839fa" => cmp(&mut r, dx, di),
        "4c39cf" => cmp(&mut r, di, r9),
        "4c39c7" => cmp(&mut r, di, r8),
        "4839d0" => cmp(&mut r, ax, dx),
        "4839d1" => cmp(&mut r, cx, dx),
        "4939c8" => cmp(&mut r, r8, cx),
        "4c39c2" => cmp(&mut r, dx, r8),
        "480f42ca" => r[CX] = choose(nc, cx, dx),
        "480f47ca" => r[CX] = choose(nc, dx, cx),
        "4c0f43c2" => r[R8] = choose(r[BE].clone(), r8, dx),
        "4c0f47c1" => r[R8] = choose(nc, cx, r8),
        "48833f01" => cmp(&mut r, load(di), lit(1)),
        "4883d000" => r[AX] = choose(nc, ax.clone(), Succ(ax).expr()),
        "4885f6" => r[ZF] = compare(si, lit(0), true),
        "48833cd700" => {
            r[NZ] = load(indexed(di, dx));
            r[ZF] = compare(r[NZ].clone(), lit(0), true);
        }
        "48390cc7" => cmp(&mut r, load(indexed(di, ax)), cx),
        "0f8200000000" => {} // sum's overflow edge excluded by SumFits
        "740a" | "740f" | "74ed" => r[TAKEN] = zf,
        "75f0" => r[TAKEN] = r[NZ].clone(),
        "75ed" | "75f4" | "75ef" | "75eb" | "75e2" | "75ec" | "75e9" | "75e5" => {
            r[TAKEN] = choose(zf, lit(0), lit(1))
        }
        _ => abi::instruction(ins, &mut r)?,
    }
    Ok(r)
}

// A candidate normal form avoids repeating the parser at every
// projection during induction. It has no authority: K1 must prove
// equality of the two entire state transformers by conversion.
fn fused(code: &str) -> Check<Expr> {
    let mut r: File = std::array::from_fn(|i| get(v(0), i));
    for ins in code.split_whitespace() {
        r = transition(ins, r)?;
    }
    Ok(lam(mem(), lam(tuple_type(N), tuple(&r))))
}

fn digits(ins: &str) -> Vec<u64> {
    ins.chars()
        .map(|x| u64::from(x.to_digit(16).unwrap()))
        .collect()
}
fn result() -> Expr {
    Sigma(list(), pi(mem(), pi(tuple_type(N), tuple_type(N)))).expr()
}

// Compile a prefix decision tree to K1 eliminators. Discriminants need
// only separate leaves. The dependent check below validates every bit,
// including all the bits skipped by the decision tree.
fn trie(book: &mut Book, forms: &[&str]) -> Check<Expr> {
    decision(book, forms, &result(), &|book, ins| {
        let prefix = digits(ins).into_iter().rev().fold(v(0), |xs, x| cons(x, xs));
        Ok(Pair(result(), prefix, book.define(None, fused(ins)?)?).expr())
    })
}

fn decision(
    book: &mut Book,
    forms: &[&str],
    ty: &Expr,
    leaf: &impl Fn(&mut Book, &str) -> Check<Expr>,
) -> Check<Expr> {
    let first = digits(forms[0]);
    if forms.len() == 1 {
        return leaf(book, forms[0]);
    }
    let i = (0..first.len())
        .find(|&i| forms.iter().any(|x| digits(x)[i] != first[i]))
        .ok_or("ambiguous grammar")?;
    let (yes, no): (Vec<_>, Vec<_>) = forms
        .iter()
        .copied()
        .partition(|x| digits(x)[i] == first[i]);
    let test = compare(field(v(1), i), lit(first[i]), true);
    Ok(ElimNat(
        fun(ty.clone()),
        decision(book, &no, ty, leaf)?,
        fun(lam(ty.clone(), up(&decision(book, &yes, ty, leaf)?, 2))),
        test,
    )
    .expr())
}

// A program pairs the unconsumed image with the execution of a prefix.
// The empty program leaves its continuation's bytes and state unchanged.
fn empty(suffix: Expr) -> Expr {
    Pair(result(), suffix, lam(mem(), lam(tuple_type(N), v(0)))).expr()
}

fn parse_block(
    book: &mut Book,
    bytes: &[u8],
    code: &str,
    mut suffix: Expr,
    split: usize,
) -> Check<(Expr, Expr, Expr)> {
    let mut forms = code.split_whitespace().collect::<Vec<_>>();
    forms.sort_unstable();
    forms.dedup();
    let tree = trie(book, &forms)?;
    let parse = book.define(None, lam(list(), lam(list(), tree)))?;
    // raw tail proof m s. Execution order is fixed here in K1.
    let pair = parse.apps([v(1), Fst(v(0)).expr()]);
    let valid = eq(list(), v(1), Fst(pair.clone()).expr());
    let first = Snd(up(&pair, 3)).expr().apps([v(1), v(0)]);
    let rest = Snd(v(3)).expr().apps([v(1), first]);
    let body = Pair(result(), v(2), lam(mem(), lam(tuple_type(N), rest))).expr();
    let prepend = book.define(None, lam(list(), lam(result(), lam(valid, body))))?;
    let raw = bytes
        .iter()
        .flat_map(|b| [u64::from(b >> 4), u64::from(b & 15)])
        .collect::<Vec<_>>();

    let mut anchor = suffix.clone();
    let mut limit = raw.len();
    let mut program = empty(suffix.clone());
    let mut after = Snd(program.clone()).expr();
    let mut end = raw.len();
    for (idx, ins) in code
        .split_ascii_whitespace()
        .collect::<Vec<_>>()
        .into_iter()
        .enumerate()
        .rev()
    {
        let begin = end - ins.len();
        let stream = raw[begin..end]
            .iter()
            .rev()
            .fold(suffix.clone(), |xs, &x| cons(x, xs));
        let stream = book.define(None, stream)?;
        if idx + 1 == split {
            after = Snd(program).expr();
            program = empty(suffix);
        }
        let op = prepend.apps([stream.clone(), program, Refl(list(), stream.clone()).expr()]);
        program = book.define(None, op)?;
        suffix = stream;
        end = begin;
        // Check each stretch against a direct serialization of .text.
        // Share the tail constant to stay under K1's conversion depth.
        if limit - end >= 32 || end == 0 {
            let mut image = anchor;
            for &b in bytes[end / 2..limit / 2].iter().rev() {
                image = cons((b >> 4).into(), cons((b & 15).into(), image));
            }
            book.define(
                Some(eq(list(), suffix.clone(), image)),
                Refl(list(), suffix.clone()).expr(),
            )?;
            anchor = suffix.clone();
            limit = end;
        }
    }
    Ok((Snd(program).expr(), after, suffix))
}

struct Snapshot {
    run: Expr,
    proof: Expr,
    spec: Expr,
    reverse: Option<swap::Reverse>,
}

pub(super) fn decode(
    book: &mut Book,
    k: Kernel,
    text: &[u8],
    entry: &str,
    code: &str,
    exit: &str,
) -> Check<(Expr, Expr)> {
    let start = entry.replace(' ', "").len() / 2;
    let end = start + code.replace(' ', "").len() / 2;
    let return_len = if matches!(k, CopySlice | DotProduct | FindZero) {
        2
    } else {
        1
    };
    let (returns, _, tail) = parse_block(book, &text[end..], exit, nil(), return_len)?;
    let search = matches!(k, FindZero | MemcmpU64);
    let (first, second, tail) = parse_block(
        book,
        &text[start..end],
        code,
        tail,
        if search { 3 } else { 0 },
    )?;
    let (setup, _, image) = parse_block(book, &text[..start], entry, tail, 0)?;
    // Normalize the checked prologue once. This avoids reducing the
    // prefix parser separately at every projection in the source proof.
    let init = book.define(None, fused(entry)?)?;
    let ty = pi(mem(), pi(tuple_type(N), tuple_type(N)));
    book.define(Some(eq(ty.clone(), setup, init.clone())), Refl(ty, init.clone()).expr())?;
    let setup = init;
    abi::prove(book, k, setup.clone(), returns)?;
    // Search enters at the data comparison. The advance and JE form a
    // separate block, executed only on a successful comparison.
    let mut advance = None;
    let run = if search {
        let check = first;
        advance = Some(check.clone());
        let (idx, len) = if k == FindZero { (DX, AX) } else { (AX, SI) };
        let next = Succ(get(v(0), idx)).expr();
        let expected = compare(get(v(0), len), next.clone(), true);
        let s = check.apps([v(1), v(0)]);
        let ty = pi(
            mem(),
            pi(tuple_type(N), equal(get(s, TAKEN), expected.clone())),
        );
        book.define(
            Some(ty),
            lam(mem(), lam(tuple_type(N), Refl(Nat.expr(), expected).expr())),
        )?;
        second
    } else {
        first
    };
    let data = if search {
        code.split_whitespace()
            .skip(3)
            .collect::<Vec<_>>()
            .join(" ")
    } else {
        code.to_owned()
    };
    let fast = book.define(None, fused(&data)?)?;
    let t = pi(mem(), pi(tuple_type(N), tuple_type(N)));
    let conversion = book.define(
        Some(eq(t.clone(), run, fast.clone())),
        Refl(t, fast.clone()).expr(),
    )?;
    let run = fast;
    let step = project(book, k, run.clone())?;
    let (read, write) = bytes::memory(book)?;
    let mut snapshot = None;
    let mut theorem = bytes::refine(
        book,
        k,
        run.clone(),
        step.clone(),
        read.clone(),
        write.clone(),
    )?;
    if matches!(
        k,
        AxpyInplace
            | CopySlice
            | FillU64
            | ZeroU64
            | ScaleInplace
            | SquareInplace
            | AddInplace
            | CapInplace
            | FloorInplace
            | ClampInplace
    ) {
        let full = maps::prove(book, k, run, setup, read.clone(), write.clone())?;
        theorem = book.both(theorem, full.proof.clone())?;
        snapshot = Some(full);
    } else if matches!(k, CountZero | DotProduct | FindZero | MemcmpU64) {
        let flat = match k {
            CountZero => Some(count(book, step.clone())?),
            DotProduct => Some(dot(book, step.clone())?),
            _ => None,
        };
        let full = scalars::prove(book, k, run, setup, read.clone(), flat, advance)?;
        theorem = book.both(theorem, full.proof.clone())?;
        snapshot = Some(full);
    } else if k == Sum {
        let full = scalars::sum_loop(book, run, setup, read.clone())?;
        theorem = book.both(theorem, full)?;
    } else {
        let full = swap::prove(book, run, setup, read.clone(), write.clone(), step.clone())?;
        theorem = book.both(theorem, full.proof.clone())?;
        snapshot = Some(full);
    }
    let trace = rip::prove(book, k, image, [entry, code, exit], read, write, snapshot)?;
    let theorem = book.both(trace, theorem)?;
    Ok((step, book.both(conversion, theorem)?))
}

// Instantiate a single iteration at representative disjoint addresses.
// The list invariant supplies the current operands and the tail result.
fn project(book: &mut Book, k: Kernel, run: Expr) -> Check<Expr> {
    let [x, y, z] = [v(2), v(1), v(0)];
    let mut r: File = std::array::from_fn(|_| lit(0));
    let two = |a: Expr, b: Expr| fun(choose(v(0), up(&b, 1), up(&a, 1)));
    let mut result = DATA;
    let m = match k {
        Sum => {
            r[AX] = x;
            r[SI] = lit(1);
            result = AX;
            fun(up(&y, 1))
        }
        CountZero => {
            r[AX] = y;
            result = AX;
            fun(up(&x, 1))
        }
        DotProduct => {
            r[SI] = x;
            r[R9] = lit(8);
            result = SI;
            two(y, z.clone())
        }
        AxpyInplace => {
            r[R10] = x;
            r[CX] = lit(8);
            two(y, z.clone())
        }
        MemcmpU64 => {
            r[DX] = lit(8);
            result = TAKEN;
            two(x, y)
        }
        FindZero => {
            result = TAKEN;
            fun(up(&x, 1))
        }
        ReverseInplace => {
            r[DX] = lit(8);
            two(x, y)
        }
        _ => {
            r[DX] = y;
            r[CX] = z.clone();
            fun(up(&x, 1))
        }
    };
    let s = run.apps([m, tuple(&r)]);
    let val = get(s.clone(), result);
    let body = match k {
        MemcmpU64 | FindZero => choose(val, Succ(z).expr(), Zero.expr()),
        ReverseInplace => choose(z, get(s, PREV_DATA), val),
        _ => val,
    };

    if k == CountZero {
        return book.define(None, fun(fun(fun(body).app(lit(0)))));
    }
    book.define(None, fun(fun(fun(body))))
}

mod bytes;
mod rip;

mod abi;

mod maps;

mod scalars;
mod swap;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decoder_rejects_wrong_operands_without_the_outer_image_pin() {
        // Call the K1 decoder directly. Neither the ELF check nor the
        // independent packed-text equality participates in this test.
        let (env, _, prefix) = source(FillU64);
        let mut book = Book {
            env,
            decls: wire::decode(&prefix).unwrap(),
        };
        let (_, code, _) = encoding(FillU64);
        let original = [0x48, 0x89, 0x17, 0x48, 0x83, 0xc7, 8, 0x48, 0x39, 0xcf, 0x75, 0xf4];
        parse_block(&mut book, &original, code, nil(), 0).unwrap();
        for i in 0..original.len() {
            let mut bytes = original;
            bytes[i] ^= 1;
            let err = parse_block(&mut book, &bytes, code, nil(), 0).unwrap_err();
            assert!(err.contains("Mismatch"), "byte {i}: {err}");
        }
    }
}
