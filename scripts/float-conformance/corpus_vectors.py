"""Floating-point vectors out of x86-hol's hardware observations.

python3 -I corpus_vectors.py <cases.json> <vectors.tsv>

cases.json is what scripts/hol-import/parse_cases.py writes. Each observation
that runs one SSE, AVX, FMA or F16C arithmetic instruction on register (or
[rax]) operands gives one vector per lane computed:

    source  op  format  mode  a  b  c  expected

op is add, sub, mul, div, sqrt, fma or convert; format is b16, b32 or b64
(for convert, from>to); mode is the MXCSR rounding control (ne, dn, up, tz);
operands and result are the lanes' bits in hex ("-" for an absent operand).

Only the instruction's encoding is interpreted here, by the small decoder
below; what the instruction computes is taken from the processor's observed
output and never from a model. Every decoded mnemonic is checked against the
observation's own name. Observations with DAZ or FTZ set are skipped: IEEE 754
has neither.
"""
import json, sys, collections

MODES = ['ne', 'dn', 'up', 'tz']            # MXCSR.RC 00 01 10 11
ARITH = {0x58: 'add', 0x59: 'mul', 0x5C: 'sub', 0x5E: 'div', 0x51: 'sqrt', 0x5A: 'cvt'}
WIDTH = {'b16': 16, 'b32': 32, 'b64': 64}

def lanes(value, width, count):
    return [(value >> (width * i)) & ((1 << width) - 1) for i in range(count)]

class Skip(Exception):
    pass

def decode(code):
    """(map, pp, W, L, vvvv or None, opcode, modrm, rest) for one SSE or VEX instruction."""
    i, pp, vvvv, w, l = 0, 0, None, 0, 0
    while code[i] in (0x66, 0xF3, 0xF2):
        pp = {0x66: 1, 0xF3: 2, 0xF2: 3}[code[i]]; i += 1
    if code[i] & 0xF0 == 0x40:
        raise Skip('REX')
    if code[i] == 0xC5:
        b = code[i + 1]
        if not b & 0x80: raise Skip('VEX.R')
        vvvv, l, pp, mm = (~b >> 3) & 15, (b >> 2) & 1, b & 3, 1
        i += 2
    elif code[i] == 0xC4:
        b1, b2 = code[i + 1], code[i + 2]
        if b1 & 0xE0 != 0xE0: raise Skip('VEX.RXB')
        mm, w, vvvv, l, pp = b1 & 31, b2 >> 7, (~b2 >> 3) & 15, (b2 >> 2) & 1, b2 & 3
        i += 3
    elif code[i] == 0x0F:
        i += 1; mm = 1
        if code[i] == 0x38: mm = 2; i += 1
        elif code[i] == 0x3A: mm = 3; i += 1
    else:
        raise Skip('not 0F')
    return mm, pp, w, l, vvvv, code[i], code[i + 1], code[i + 2:]

def vectors(c):
    code = c['bytes']
    mm, pp, w, l, vvvv, op, modrm, rest = decode(code)
    mod, reg, rm = modrm >> 6, (modrm >> 3) & 7, modrm & 7
    vex = vvvv is not None
    xmm = [lo | (hi << 128) for lo, hi in zip(c['xmm'], c.get('ymmh', [0] * 16))]
    after = [lo | (hi << 128) for lo, hi in zip(c['xmm_after'], c.get('ymmh_after', [0] * 16))]
    def source(bits):
        if mod == 3:
            if rest: raise Skip('trailing bytes')
            return xmm[rm]
        if mod == 0 and rm == 0 and not rest:
            off = c['regs'][0] - 0x200000
            n = bits // 8
            if off < 0 or off + n > len(c['data']): raise Skip('memory operand outside the data window')
            return int.from_bytes(bytes(c['data'][off:off + n]), 'little')
        raise Skip('addressing form')
    mode = MODES[(c['mxcsr'] >> 13) & 3]
    out = []
    if mm == 1 and op in ARITH:
        scalar, fmt = pp in (2, 3), 'b32' if pp in (0, 2) else 'b64'
        wd = WIDTH[fmt]
        count = 1 if scalar else (256 if l else 128) // wd
        name = ARITH[op]
        mnem = ('v' if vex else '') + name + ('s' if scalar else 'p') + ('s' if fmt == 'b32' else 'd')
        if name == 'cvt':
            to = 'b64' if fmt == 'b32' else 'b32'
            mnem = ('v' if vex else '') + 'cvt%s2%s' % (mnem[-2:], ('s' if scalar else 'p') + ('d' if to == 'b64' else 's'))
            n = 1 if scalar else (2 if not l else 4)
            src = lanes(source(wd * n), wd, n)
            got = lanes(after[reg], WIDTH[to], n)
            out = [('convert', '%s>%s' % (fmt, to), mode, a, None, None, e) for a, e in zip(src, got)]
        elif name == 'sqrt':
            src = lanes(source(wd * count), wd, count)
            out = [('sqrt', fmt, mode, a, None, None, e) for a, e in zip(src, lanes(after[reg], wd, count))]
        else:
            first = xmm[vvvv] if vex else xmm[reg]
            src = lanes(source(wd * count), wd, count)
            out = [(name, fmt, mode, a, b, None, e)
                   for a, b, e in zip(lanes(first, wd, count), src, lanes(after[reg], wd, count))]
    elif vex and mm == 2 and pp == 1 and 0x96 <= op <= 0xBF and op & 15 >= 8:
        order = {0x90: '132', 0xA0: '213', 0xB0: '231'}[op & 0xF0]
        kind = ['fmadd', 'fmsub', 'fnmadd', 'fnmsub'][((op & 15) - 8) // 2]
        scalar, fmt = bool(op & 1), 'b64' if w else 'b32'
        wd = WIDTH[fmt]
        count = 1 if scalar else (256 if l else 128) // wd
        mnem = 'v%s%s%s%s' % (kind, order, 's' if scalar else 'p', 'd' if w else 's')
        d, s2, s3 = (lanes(v, wd, count) for v in (xmm[reg], xmm[vvvv], source(wd * count)))
        x, y, z = {'132': (d, s3, s2), '213': (s2, d, s3), '231': (s2, s3, d)}[order]
        sign = 1 << (wd - 1)
        for a, b, cc, e in zip(x, y, z, lanes(after[reg], wd, count)):
            if kind in ('fnmadd', 'fnmsub'): a ^= sign          # -(a*b) is (-a)*b
            if kind in ('fmsub', 'fnmsub'): cc ^= sign
            out.append(('fma', fmt, mode, a, b, cc, e))
    elif vex and mm == 2 and pp == 1 and op == 0x13 and not w:
        n = 8 if l else 4
        mnem = 'vcvtph2ps'
        out = [('convert', 'b16>b32', mode, a, None, None, e)
               for a, e in zip(lanes(source(16 * n), 16, n), lanes(after[reg], 32, n))]
    else:
        raise Skip('not an arithmetic form')
    if not c['name'].startswith(mnem):
        raise AssertionError('%s: decoded %s, named %r' % (c['id'], mnem, c['name']))
    return out

def main():
    doc = json.load(open(sys.argv[1]))
    rows, skipped, used = [], collections.Counter(), collections.Counter()
    for c in doc['cases']:
        if c['kind'] not in ('fp', 'avx_fp') or c['outcome'] != 'reached':
            continue
        if c['mxcsr'] & 0x8040:
            skipped['DAZ or FTZ'] += 1; continue
        if c['kind'] == 'fp' and c['rip'] != c['entry'] + len(c['bytes']):
            skipped['more than one instruction'] += 1; continue
        try:
            vs = vectors(c)
        except Skip as e:
            skipped[str(e)] += 1; continue
        used[vs[0][0] if vs else 'none'] += 1
        for op, fmt, mode, a, b, cc, e in vs:
            hx = lambda v: '-' if v is None else '%x' % v
            rows.append('\t'.join([c['id'], op, fmt, mode, hx(a), hx(b), hx(cc), hx(e)]))
    open(sys.argv[2], 'w').write('\n'.join(rows) + '\n')
    print(len(rows), 'vectors from', sum(used.values()), 'observations:', dict(used))
    print('skipped:', dict(skipped))

if __name__ == '__main__':
    main()
