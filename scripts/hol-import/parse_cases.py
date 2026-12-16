"""Parse x86-hol's hardware observations (tests/x86*Cases*Script.sml) into JSON.

python3 -I parse_cases.py <x86-hol/tests> <cases.json>

Reads only; the SML files are treated as data. Each case gets a `kind` saying
which of the upstream harness's agreement predicates it is checked by
(tests/x86TestHarnessScript.sml):

  exec    agrees CpuDeFacto     run to the stop address, MXCSR 0x1F80
  fp      fp_agrees             the same with a starting MXCSR and the tables below
  avx     avx_agrees            upper YMM halves and FS/GS bases, default processor
  avx_fp  avx_fp_agrees         one step, starting MXCSR, the tables below
  x87     x87_agrees            x87 state before and after; the state is compared after a fault too
  mmx     mmx_agrees            the same record, with the MXCSR expected afterwards
  x87_slice5  x87_slice5_agrees the same, under the processor record the case names

An x87 case's `cpu` is `CpuFault` (the default processor) or `profile`: a
`CpuX87` record of what one processor returned for the transcendental
instructions, partial remainders and save-image fields. The profile itself
is not carried over, so those cases are not replayed.

The output also carries the reciprocal tables of `fp_test_cpu`, which record
what the observed processor returns for RCPPS and RSQRTPS.
"""
import json, re, sys, glob, os

HEX = r'0x([0-9a-fA-F]+)w'
CORPORA = [('x86ExecCases[0-9]*Script.sml', 'exec'), ('x86FpCases[0-9]*Script.sml', 'fp'),
           ('x86AvxFpCases[0-9]*Script.sml', 'avx_fp'), ('x86FmaCases[0-9]*Script.sml', 'avx_fp'),
           ('x86F16cCases[0-9]*Script.sml', 'avx_fp'), ('x86AvxCases[0-9]*Script.sml', 'avx'),
           ('x86GatherCases[0-9]*Script.sml', 'avx'), ('x86X87Cases[0-9]*Script.sml', 'x87'),
           ('x86MmxCases[0-9]*Script.sml', 'mmx'), ('x86X87Slice5Cases[0-9]*Script.sml', 'x87_slice5')]
KINDS = ('exec', 'fp', 'avx_fp', 'avx', 'x87', 'mmx', 'x87_slice5')
X87_KINDS = ('x87', 'mmx', 'x87_slice5')

def words(s):
    return [int(x, 16) for x in re.findall(HEX, s)]

def spell_out(body):
    """A window written `(bytes_of_num n v)`, the n little-endian bytes of v, as the list it stands for."""
    def one(m):
        n, v = int(m.group(1)), int(m.group(2), 0)
        return '[' + '; '.join('0x%xw' % ((v >> (8 * i)) & 0xff) for i in range(n)) + ']'
    return re.sub(r'\(bytes_of_num (\d+)\s+(0x[0-9a-fA-F]+|\d+)\)', one, body)

def parse_exec(case, body):
    """The exec_case at the end of every kind of case."""
    lists = re.findall(r'\[([^\]]*)\]', body)
    case['bytes'] = words(lists[0])
    case['regs'] = words(lists[1])
    case['xmm'] = words(lists[2])
    case['data'] = words(lists[3])
    entry = re.search(r'\(' + HEX + r',\s*\[', body)
    case['entry'] = int(entry.group(1), 16)
    pre = re.search(r'\],\s*' + HEX + r',\s*\[[^\]]*\],\s*' + HEX + r',\s*perm (\w) (\w) (\w),\s*perm (\w) (\w) (\w)\)', body)
    case['flags'] = int(pre.group(1), 16)
    case['ret'] = int(pre.group(2), 16)
    case['perms'] = ''.join(pre.group(i) for i in range(3, 9))
    r = re.search(r'Reached ' + HEX, body)
    if r:
        case['outcome'] = 'reached'
        case['rip'] = int(r.group(1), 16)
        case['regs_after'] = words(lists[4])
        case['xmm_after'] = words(lists[5])
        post = re.search(r'\]\s*' + HEX + r'\s+' + HEX + r',\s*\[[^\]]*\],\s*\[[^\]]*\]\)+\s*$', body)
        case['flags_after'] = int(post.group(1), 16)
        case['mask'] = int(post.group(2), 16)
        case['data_after'] = words(lists[6])
        case['stack_after'] = words(lists[7])
        assert len(lists) == 8, case['id']
    else:
        f = re.search(r'Faulted (\w+)', body)
        case['outcome'] = 'fault:' + f.group(1)
        case['data_after'] = words(lists[4])
        case['stack_after'] = words(lists[5])
        assert len(lists) == 6, case['id']
    assert len(case['regs']) == 16 and len(case['xmm']) == 16, case['id']

def parse_file(path, kind):
    text = open(path, encoding='utf-8').read()
    out = []
    pat = re.compile(r'\(\* ([^\n]*?) \*\)\nDefinition (\w+)_def\[nocompute\]:\n\s*\w+ : (\w+) =\s*(.*?)\nEnd', re.S)
    for m in pat.finditer(text):
        name, ident, ty, body = m.groups()
        body = spell_out(body)
        assert ty == kind + '_case', (ident, ty)
        case = {'name': name, 'id': ident, 'file': os.path.basename(path), 'kind': kind}
        if kind in ('fp', 'avx_fp'):
            p = re.match(r'\(' + HEX + r',\s*' + HEX + r',\s*', body)
            case['mxcsr'], case['mxcsr_after'] = int(p.group(1), 16), int(p.group(2), 16)
            body = body[p.end():]
        if kind in ('avx', 'avx_fp'):
            state = r'\(\[([^\]]*)\],\s*' + HEX + r',\s*' + HEX + r'\)'
            p = re.match(r'\(' + state + r',\s*(?:NONE|SOME ' + state + r'),\s*', body)
            case['ymmh'], case['fs'], case['gs'] = words(p.group(1)), int(p.group(2), 16), int(p.group(3), 16)
            if p.group(4) is not None:
                case['ymmh_after'] = words(p.group(4))
                case['fs_after'], case['gs_after'] = int(p.group(5), 16), int(p.group(6), 16)
            body = body[p.end():]
        if kind in X87_KINDS:
            # x87_snapshot # x87_snapshot # mask # rip # mxcsr # exec_case, behind the kind's own fields
            head = {'x87': r'\(', 'mmx': r'\(' + HEX + r',\s*\(',
                    'x87_slice5': r'\((CpuFault|CpuX87 <\|.*?save_mxcsr_mask := [^|]*\|>),\s*' + HEX + r',\s*\('}[kind]
            num = r'(0x[0-9a-fA-F]+|\d+)w'          # a case that faults records `([], 0w, 0w, 0w)` afterwards
            snap = r'\(\[([^\]]*)\],\s*' + num + r',\s*' + num + r',\s*' + num + r'\)'
            p = re.match(head + snap + r',\s*' + snap + r',\s*' + num + r',\s*' + num + r',\s*' + num + r',\s*', body, re.S)
            g = list(p.groups())
            case['cpu'] = 'CpuFault'
            if kind == 'x87_slice5': case['cpu'] = 'CpuFault' if g.pop(0) == 'CpuFault' else 'profile'
            expected = int(g.pop(0), 16) if kind != 'x87' else None
            case['st'], case['st_after'] = words(g[0]), words(g[4])
            case['fcw'], case['fsw'], case['tags'] = (int(x, 0) for x in g[1:4])
            case['fcw_after'], case['fsw_after'], case['tags_after'] = (int(x, 0) for x in g[5:8])
            case['x87_mask'], case['x87_rip'], case['mxcsr'] = (int(x, 0) for x in g[8:11])
            case['mxcsr_after'] = case['mxcsr'] if expected is None else expected
            assert len(case['st']) == 8 and len(case['st_after']) in (0, 8), ident
            body = body[p.end():]
        parse_exec(case, body)
        assert ('ymmh_after' in case) == (case['outcome'] == 'reached') or kind in ('exec', 'fp') + X87_KINDS, ident
        out.append(case)
    return out

def tables(path):
    """The (argument, result) pairs of fp_test_cpu, special entries appended to both tables."""
    text = open(path, encoding='utf-8').read()
    body = re.search(r'Definition fp_test_cpu_def:(.*?)\nEnd', text, re.S).group(1)
    num = lambda s: int(s, 0)                 # these lists also write 0w
    lists = [[[num(a), num(b)] for a, b in re.findall(r'\((\w+)w,\s*(\w+)w\)', l)]
             for l in re.findall(r'\[([^\]]*)\]', body)]
    special, rcp, rsqrt = lists
    return rcp + special, rsqrt + special

if __name__ == '__main__':
    src, dst = sys.argv[1], sys.argv[2]
    cases = []
    for pattern, kind in CORPORA:
        files = sorted(glob.glob(os.path.join(src, pattern)), key=lambda p: int(re.search(r'Cases(\d+)', p).group(1)))
        for p in files:
            cases += parse_file(p, kind)
    assert len({c['id'] for c in cases}) == len(cases)
    rcp, rsqrt = tables(os.path.join(src, 'x86TestHarnessScript.sml'))
    json.dump({'cases': cases, 'rcp': rcp, 'rsqrt': rsqrt}, open(dst, 'w'))
    for kind in KINDS:
        sel = [c for c in cases if c['kind'] == kind]
        note = ''
        if kind in X87_KINDS: note = '; %d under a recorded processor profile' % sum(c['cpu'] == 'profile' for c in sel)
        print('%-10s %5d cases; %d reached, %d faulted%s' % (kind, len(sel), sum(c['outcome'] == 'reached' for c in sel),
                                                             sum(c['outcome'] != 'reached' for c in sel), note))
