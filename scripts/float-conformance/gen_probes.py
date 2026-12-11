"""Turn float vectors into Heather probes of lib/std/num/float.

python3 -I gen_probes.py eval <vectors.tsv> <outdir> <per-file>
    files `sweep_NNNNN.hthr`, each defining `out: List<Bool>` (one bit per
    vector: the library's result equals the recorded one), for `heather eval`.
python3 -I gen_probes.py report <vectors.tsv> <outdir>
    reads the `sweep_NNNNN.out` that `heather eval` wrote for each file and
    says, per operation and format, how many vectors agreed, lists the ones
    that did not, and counts the vectors whose file gave no answer.
python3 -I gen_probes.py sample <vectors.tsv> <n>
    prints, for each operation and format and each kind of outcome (`outcome`
    below: an invalid operation, a NaN passed on, overflow, a division by
    zero, a zero result, a subnormal one, any other), n evenly spaced vectors
    among those a probe can state; 2n of the last kind.
python3 -I gen_probes.py theorems <vectors.tsv> <out.hthr> <header-file>
    one module of `refl` theorems, for the kernel; the header file's text
    comes first.

A vector line is `source op format mode a b c expected` (corpus_vectors.py,
host_vectors.c). Bits become library values here, so this mapping is part of
what a probe trusts: sign, biased exponent `e` and fraction `f` of an IEEE
interchange encoding are

    e all ones, f = 0     Inf(sign)
    e all ones, f != 0    NaN            (payloads and signalling are not modelled)
    e = 0                 Finite(sign, f, 0)                  zero and subnormals
    otherwise             Finite(sign, f + 2^frac, e - 1)

and a recorded NaN is matched by `is_nan`, whatever its payload.

binary64. The library's operations round in half-units of the format's least
exponent, a 1075-bit count at binary64, and do not evaluate there
(issues/nat-wide-evaluation.md). A vector whose result is binary64 is
therefore checked through `Format::round_dyadic_win`, the library's proved
rounding of an exact dyadic in a window of the format: the exact sum, product
or fused result of the operands is formed as a dyadic and rounded. That covers
finite operands with a nonzero exact result (the sign of an exact zero and the
special values are decided by the operation, not by rounding); division and
square root, whose exact results are not dyadic, are left out. So is a sum
whose terms lie more than WIDTH_LIMIT bits apart (an environment variable,
default 2048): `Dyadic::add` writes a sum at the lesser exponent, a mantissa
2098 bits wide for the largest and the least binary64 values, which the
kernel does not round inside its default budget, and a few hundred bits
already cost seconds there. `eval` reports what it leaves out.
"""
import os, sys

FORMATS = {'b16': (10, 5, 'binary16()', 'h'), 'b32': (23, 8, 'binary32()', 's'), 'b64': (52, 11, 'binary64()', 'd')}
WIDTH_LIMIT = int(os.environ.get('WIDTH_LIMIT', '2048'))
MODES = {'ne': 'NearestEven', 'dn': 'TowardNeg', 'up': 'TowardPos', 'tz': 'TowardZero'}
HEADER = '''import logic; import bool; import nat; import option; import int; import omega; import rat;
import dyadic; import float; import round; import error; import arith; import round_real;
'''
HELPERS = ''.join('''fn %(p)sf(neg: Bool, m, b: Nat, ok: %(F)s.canonical(m, b).IsTrue()) → Float(%(F)s) { Fin(Finite(neg, m, b, ok)) }
fn %(p)sq(neg: Bool, m, b: Nat, ok: %(F)s.canonical(m, b).IsTrue()) → Finite(%(F)s) { Finite(neg, m, b, ok) }
fn %(p)si(neg: Bool) → Float(%(F)s) { Inf(neg, trivial) }
fn %(p)sn() → Float(%(F)s) { NaN(trivial) }
''' % {'p': p, 'F': F} for _, _, F, p in FORMATS.values())
EQ = '''fn same_float({F: Format}, a, b: Float(F)) → Bool {
    match a {
        Fin(x) => (match b { Fin(y) => x.neg.same(y.neg) && x.mag.same(y.mag) && x.bexp.same(y.bexp), Inf(_, _) => False, NaN(_) => False }: Bool),
        Inf(m, _) => (match b { Fin(_) => False, Inf(n, _) => m.same(n), NaN(_) => False }: Bool),
        NaN(_) => (match b { Fin(_) => False, Inf(_, _) => False, NaN(_) => True }: Bool)
    }
}
'''

def is_nan(fmt, bits):
    frac, ebits, _, _ = FORMATS[fmt]
    return (bits >> frac) & ((1 << ebits) - 1) == (1 << ebits) - 1 and bits & ((1 << frac) - 1) != 0

def value(fmt, bits):
    frac, ebits, _, p = FORMATS[fmt]
    neg = 'True' if bits >> (frac + ebits) else 'False'
    e, f = (bits >> frac) & ((1 << ebits) - 1), bits & ((1 << frac) - 1)
    if e == (1 << ebits) - 1:
        return '%si(%s)' % (p, neg) if f == 0 else '%sn()' % p
    if e == 0:
        return '%sf(%s, %d, 0, trivial)' % (p, neg, f)
    return '%sf(%s, %d, %d, trivial)' % (p, neg, f + (1 << frac), e - 1)

def finite(fmt, bits):
    """The Finite behind a finite value's bits, as a term and as its dyadic (mantissa, exponent); None for Inf and NaN."""
    frac, ebits, _, p = FORMATS[fmt]
    neg = bits >> (frac + ebits)
    e, f = (bits >> frac) & ((1 << ebits) - 1), bits & ((1 << frac) - 1)
    if e == (1 << ebits) - 1:
        return None
    mag, bexp = (f, 0) if e == 0 else (f + (1 << frac), e - 1)
    qmin = 2 - (1 << (ebits - 1)) - frac
    return '%sq(%s, %d, %d, trivial)' % (p, 'True' if neg else 'False', mag, bexp), (-mag if neg else mag, qmin + bexp)

# Dyadic::mul and Dyadic::add as lib/std/num/float/dyadic.hthr computes them: a sum is taken at the lesser
# exponent, so its mantissa is as wide as the operands are far apart, whatever its value.
def dmul(x, y): return x[0] * y[0], x[1] + y[1]
def dadd(x, y):
    e = min(x[1], y[1])
    return x[0] * 2 ** (x[1] - e) + y[0] * 2 ** (y[1] - e), e
def dwidth(x, y): return abs(x[1] - y[1]) + max(abs(x[0]).bit_length(), abs(y[0]).bit_length(), 1)

def windowed(op, fmt, mode, a, b, c):
    """A binary64 result through round_dyadic_win, or the reason it is left out."""
    frm = fmt.split('>')[0]
    if op in ('div', 'sqrt'):
        return None, op + ' at binary64'
    if op == 'sub':
        op, b = 'add', b ^ (1 << 63)
    xs = [finite(frm, v) for v in (a, b, c) if v is not None]
    if any(x is None for x in xs):
        return None, 'special value at binary64'
    ts, vs = [x[0] + '.dyadic()' for x in xs], [x[1] for x in xs]
    if op == 'add': exact, width = dadd(vs[0], vs[1]), dwidth(vs[0], vs[1])
    elif op == 'mul': exact, width = dmul(vs[0], vs[1]), 0
    elif op == 'fma': exact, width = dadd(dmul(vs[0], vs[1]), vs[2]), dwidth(dmul(vs[0], vs[1]), vs[2])
    else: exact, width = vs[0], 0
    if exact[0] == 0:
        return None, 'exact zero at binary64'
    if width > WIDTH_LIMIT:
        return None, 'exact sum wider than %d bits at binary64' % WIDTH_LIMIT
    d = {'add': '%s + %s', 'mul': '%s * %s', 'fma': '%s * %s + %s', 'convert': '%s'}[op] % tuple(ts)
    return 'binary64().round_dyadic_win(%s, %s)' % (MODES[mode], d), None

def outcome(op, fmt, a, b, c, e):
    """What sort of outcome a vector records, read off the bits alone."""
    frm, to = fmt.split('>')[0], fmt.split('>')[-1]
    def cls(f, bits):
        frac, ebits, _, _ = FORMATS[f]
        ex, fr = (bits >> frac) & ((1 << ebits) - 1), bits & ((1 << frac) - 1)
        return ('nan' if fr else 'inf') if ex == (1 << ebits) - 1 else ('zero' if fr == 0 else 'subnormal') if ex == 0 else 'normal'
    ins, out = [cls(frm, v) for v in (a, b, c) if v is not None], cls(to, e)
    if out == 'nan': return 'nan passed on' if 'nan' in ins else 'invalid'
    if out == 'inf': return 'infinite operand' if 'inf' in ins else 'division by zero' if op == 'div' and ins[1] == 'zero' else 'overflow'
    return out

def parse(line):
    src, op, fmt, mode, a, b, c, e = line.rstrip('\n').split('\t')
    num = lambda s: None if s == '-' else int(s, 16)
    return src, op, fmt, mode, num(a), num(b), num(c), num(e)

def call(op, fmt, mode, a, b, c):
    """The library call and the format of its result; (None, reason) for a vector that is left out."""
    if fmt.split('>')[-1] == 'b64':
        term, why = windowed(op, fmt, mode, a, b, c)
        return (term, 'b64') if term else (None, why)
    m = 'mode := ' + MODES[mode]
    if op == 'convert':
        frm, to = fmt.split('>')
        return 'Float::convert(%s, %s, %s)' % (value(frm, a), FORMATS[to][2], m), to
    if op == 'sqrt':
        return 'Float::sqrt(%s, %s)' % (value(fmt, a), m), fmt
    if op == 'fma':
        return 'Float::fma(%s, %s, %s, %s)' % (value(fmt, a), value(fmt, b), value(fmt, c), m), fmt
    return 'Float::%s(%s, %s, %s)' % (op, value(fmt, a), value(fmt, b), m), fmt

def main():
    kind, src = sys.argv[1], sys.argv[2]
    vecs = [parse(l) for l in open(src) if l.strip() and not l.startswith('#')]
    if kind == 'eval':
        out, per = sys.argv[3], int(sys.argv[4])
        import collections, json
        left_out, kept = collections.Counter(), []
        for i, v in enumerate(vecs):
            term, to = call(*v[1:7])
            if term is None: left_out[to] += 1
            else: kept.append((i, term, to, v[7]))
        for k in range(0, len(kept), per):
            rows = []
            for i, term, to, e in kept[k:k + per]:
                rows.append('(%s).is_nan()' % term if is_nan(to, e) else 'same_float(%s, %s)' % (term, value(to, e)))
            with open('%s/sweep_%05d.hthr' % (out, k), 'w') as f:
                f.write(HEADER + HELPERS + EQ + 'def out: List<Bool> = [\n    %s\n];\n' % ',\n    '.join(rows))
            json.dump([i for i, _, _, _ in kept[k:k + per]], open('%s/sweep_%05d.ids.json' % (out, k), 'w'))
        json.dump(dict(left_out), open(out + '/left_out.json', 'w'))
        print(len(kept), 'vectors to evaluate;', 'left out:', dict(left_out))
    elif kind == 'sample':
        n, groups = int(sys.argv[3]), {}
        for line in open(src):
            if not line.strip() or line.startswith('#'): continue
            v = parse(line)
            if call(*v[1:7])[0] is not None: groups.setdefault((v[1], v[2], outcome(v[1], v[2], *v[4:8])), []).append(line)
        for (_, _, what), lines in groups.items():
            m = 2 * n if what == 'normal' else n
            for k in sorted({i * len(lines) // m for i in range(m)}): sys.stdout.write(lines[k])
    elif kind == 'report':
        import collections, json, os, re
        out = sys.argv[3]
        agree, differ, silent = collections.Counter(), [], collections.Counter()
        for name in sorted(os.listdir(out)):
            if not name.endswith('.ids.json'): continue
            ids = json.load(open(os.path.join(out, name)))
            path = os.path.join(out, name[:-len('.ids.json')] + '.out')
            text = open(path).read() if os.path.exists(path) else ''
            answer = re.search(r'^\[(.*)\]$', text, re.M)
            bits = answer.group(1).split(', ') if answer else []
            for i, b in zip(ids, bits if len(bits) == len(ids) else [None] * len(ids)):
                group = '%-7s %s' % (vecs[i][1], vecs[i][2])
                if b == 'True': agree[group] += 1
                elif b == 'False': differ.append(i)
                else: silent[group] += 1
        for group in sorted(set(agree) | set(silent)):
            print('%-16s %6d agree%s' % (group, agree[group], ', %d without an answer' % silent[group] if silent[group] else ''))
        left = os.path.join(out, 'left_out.json')
        if os.path.exists(left): print('left out:', json.load(open(left)))
        print('total: %d agree, %d differ, %d without an answer' % (sum(agree.values()), len(differ), sum(silent.values())))
        for i in differ:
            source, op, fmt, mode, a, b, c, e = vecs[i]
            print('DIFFERS line %d: %s %s %s %s' % (i + 1, op, fmt, mode, ' '.join('-' if v is None else '%x' % v for v in (a, b, c, e))))
        sys.exit(1 if differ else 0)
    else:
        out, title = sys.argv[3], open(sys.argv[4]).read()
        lines = []
        for i, (source, op, fmt, mode, a, b, c, e) in enumerate(vecs):
            term, to = call(op, fmt, mode, a, b, c)
            if term is None: raise SystemExit('vector %d cannot be stated: %s' % (i, to))
            goal = '(%s).is_nan() = True' % term if is_nan(to, e) else '%s = %s' % (term, value(to, e))
            lines.append('theorem v%d(): %s { refl }' % (i, goal))
        with open(out, 'w') as f:
            f.write(title + HEADER + HELPERS + '\n' + '\n'.join(lines) + '\n')

if __name__ == '__main__':
    main()
