"""Compare replay outputs with the observations: python3 -I compare_replay.py cases.json outdir [shown]"""
import json, sys, os, re, collections
cases = {c['id']: c for c in json.load(open(sys.argv[1]))['cases']}
out = sys.argv[2]
FAULT = {'Unsupported': 1, 'Fetch': 2, 'Load': 3, 'Store': 4, 'Divide': 5, 'Alignment': 6}
tot = collections.defaultdict(collections.Counter); bad = []; by_mn = collections.Counter()
def wide(lo, hi): return [l + (h << 64) for l, h in zip(lo, hi)]
for f in sorted(os.listdir(out)):
    if not f.endswith('.ids.json'): continue
    ids = json.load(open(os.path.join(out, f)))
    res = os.path.join(out, f.replace('.ids.json', '.out'))
    if not os.path.exists(res):
        for cid in ids: tot[cases[cid]['kind']]['not run'] += 1
        continue
    text = open(res).read()
    m = re.search(r'^\[\[.*\]\]$', text, re.M)
    if not m:
        for cid in ids: tot[cases[cid]['kind']]['no result'] += 1
        bad.append((f, 'file failed: ' + text.strip().splitlines()[-1][:160] if text.strip() else 'empty')); continue
    rows = json.loads(m.group(0))
    for cid, row in zip(ids, rows):
        c = cases[cid]; kind = c['kind']
        fault, rip, flags, regs = row[0], row[1], row[2], row[3:19]
        xmm, mxcsr, ymmh = wide(row[19:35], row[35:51]), row[51], wide(row[52:68], row[68:84])
        fs, gs, windows = row[84], row[85], row[86:]
        want_windows = c['data_after'] + c['stack_after']
        diff = []
        def check(name, got, want):
            if got != want: diff.append(name)
        if c['outcome'] == 'reached':
            check('fault', fault, 0); check('rip', rip, c['rip']); check('flags', flags, c['flags_after'] & c['mask'])
            check('regs', regs, c['regs_after']); check('xmm', xmm, c['xmm_after'])
            if 'ymmh_after' in c:
                check('ymmh', ymmh, c['ymmh_after']); check('fs', fs, c['fs_after']); check('gs', gs, c['gs_after'])
        else:
            want = FAULT[c['outcome'].split(':')[1]]
            if fault != want: diff.append('fault(got %d, want %d)' % (fault, want))
        check('mxcsr', mxcsr, c.get('mxcsr_after', 0x1F80))
        check('memory', windows, want_windows)
        tot[kind]['run'] += 1
        if diff:
            tot[kind]['disagree'] += 1; bad.append((cid, c['name'], diff)); by_mn[c['name'].split()[0] + ' ' + ','.join(diff)] += 1
        else:
            tot[kind]['agree'] += 1
for kind in ('exec', 'fp', 'avx_fp', 'avx'):
    if kind in tot: print('%-6s %s' % (kind, dict(tot[kind])))
for k, v in by_mn.most_common(40): print('  %4d %s' % (v, k))
for b in bad[:int(sys.argv[3]) if len(sys.argv) > 3 else 15]: print('  ', b)
