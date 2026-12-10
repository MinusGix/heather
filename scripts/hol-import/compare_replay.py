"""Compare replay outputs with the observations: python3 -I compare_replay.py cases.json outdir"""
import json, sys, os, re, collections
cases = {c['id']: c for c in json.load(open(sys.argv[1]))}
out = sys.argv[2]
FAULT = {'Unsupported': 1, 'Fetch': 2, 'Load': 3, 'Store': 4, 'Divide': 5, 'Alignment': 6}
tot = collections.Counter(); bad = []; by_mn = collections.Counter()
for f in sorted(os.listdir(out)):
    if not f.endswith('.ids.json'): continue
    ids = json.load(open(os.path.join(out, f)))
    res = os.path.join(out, f.replace('.ids.json', '.out'))
    if not os.path.exists(res):
        tot['not run'] += len(ids); continue
    text = open(res).read()
    m = re.search(r'^\[\[.*\]\]$', text, re.M)
    if not m:
        tot['no result'] += len(ids); bad.append((f, 'chunk failed: ' + text.strip().splitlines()[-1][:160] if text.strip() else 'empty')); continue
    rows = json.loads(m.group(0))
    for cid, row in zip(ids, rows):
        c = cases[cid]
        nwin = len(c.get('data_after', [])) + len(c.get('stack_after', []))
        fault, rip, flags, regs = row[0], row[1], row[2], row[3:19]
        if len(row) == 35 + nwin:      # older runs printed whole xmm values
            xmm, rest = row[19:35], row[35:]
        else:
            xmm, rest = [lo + (hi << 64) for lo, hi in zip(row[19:35], row[35:51])], row[51:]
        if c['outcome'] == 'reached':
            exp = (0, c['rip'], c['flags_after'] & c['mask'], c['regs_after'], c['xmm_after'], c['data_after'] + c['stack_after'])
            got = (fault, rip, flags, regs, xmm, rest)
            names = ['fault', 'rip', 'flags', 'regs', 'xmm', 'memory']
            diff = [n for n, e, g in zip(names, exp, got) if e != g]
        else:
            kind = c['outcome'].split(':')[1]
            diff = [] if fault == FAULT[kind] and rest == c.get('data_after', []) + c.get('stack_after', []) else ['fault(got %d, want %s)' % (fault, kind)]
        tot['run'] += 1
        if diff:
            tot['disagree'] += 1; bad.append((cid, c['name'], diff)); by_mn[c['name'].split()[0] + ' ' + ','.join(diff)] += 1
        else:
            tot['agree'] += 1
print(dict(tot))
for k, v in by_mn.most_common(40): print('  %4d %s' % (v, k))
for b in bad[:int(sys.argv[3]) if len(sys.argv) > 3 else 15]: print('  ', b)
