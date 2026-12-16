"""Compare replay outputs with the observations.

python3 -I compare_replay.py cases.json outdir [shown] [--record file commit]

What is compared, per kind of case, is what the upstream agreement predicate
of that kind compares (tests/x86TestHarnessScript.sml): `outcome_agrees`, the
MXCSR and the two memory windows; for the x87 kinds also `rip`, and the x87
control word, masked status word, tags and registers, which mmx and
x87_slice5 skip once the model has faulted.

Every case is counted once, under the best its files gave: a row, else no
result (its file ran and gave none), else not run. A case can be in two
files after a rerun with another chunk size or a split (gen_replay.py).

--record writes the counts, and the cases without a result by the first
word of their name and the cause, as the checked-in record of a whole
replay (vendor/sequent-isa/replay.tsv); commit is the x86-hol commit the
observations come from.
"""
import json, sys, os, re, collections
args, record = sys.argv[1:], None
if '--record' in args:
    k = args.index('--record'); record = args[k + 1:k + 3]; del args[k:k + 3]
cases = {c['id']: c for c in json.load(open(args[0]))['cases']}
out = args[1]
FAULT = {'Unsupported': 1, 'Fetch': 2, 'Load': 3, 'Store': 4, 'Divide': 5, 'Alignment': 6}
X87_KINDS = ('x87', 'mmx', 'x87_slice5')
RANK = {'not run': 0, 'no result': 1, 'row': 2}
def wide(lo, hi): return [l + (h << 64) for l, h in zip(lo, hi)]

got = {}            # case id -> (what, the row or why there is none)
def put(cid, what, payload):
    if cid not in got or RANK[what] > RANK[got[cid][0]]: got[cid] = (what, payload)
for f in sorted(os.listdir(out)):
    if not f.endswith('.ids.json'): continue
    ids = json.load(open(os.path.join(out, f)))
    res = os.path.join(out, f[:-len('.ids.json')] + '.out')
    if not os.path.exists(res):
        for cid in ids: put(cid, 'not run', None)
        continue
    text = open(res).read()
    m = re.search(r'^\[\[.*\]\]$', text, re.M)
    rows = json.loads(m.group(0)) if m else []
    why = next((l for l in text.splitlines() if l.startswith('error')), 'no verdict')[:90]
    for i, cid in enumerate(ids):
        if i < len(rows): put(cid, 'row', rows[i])
        else: put(cid, 'no result', why)

def differences(c, row):
    kind = c['kind']
    fault, rip, flags, regs = row[0], row[1], row[2], row[3:19]
    xmm, mxcsr, ymmh = wide(row[19:35], row[35:51]), row[51], wide(row[52:68], row[68:84])
    fs, gs, fcw, status, tags, st, windows = row[84], row[85], row[86], row[87], row[88], wide(row[89:97], row[97:105]), row[105:]
    diff = []
    def check(name, have, want):
        if have != want and name not in diff: diff.append(name)
    if c['outcome'] == 'reached':
        check('fault', fault, 0); check('rip', rip, c['rip']); check('flags', flags, c['flags_after'])
        check('regs', regs, c['regs_after']); check('xmm', xmm, c['xmm_after'])
        if 'ymmh_after' in c:
            check('ymmh', ymmh, c['ymmh_after']); check('fs', fs, c['fs_after']); check('gs', gs, c['gs_after'])
    else:
        want = FAULT[c['outcome'].split(':')[1]]
        if fault != want: diff.append('fault(got %d, want %d)' % (fault, want))
    if kind in X87_KINDS: check('rip', rip, c['x87_rip'])
    if kind not in X87_KINDS or kind == 'x87' or fault == 0:
        check('mxcsr', mxcsr, c.get('mxcsr_after', 0x1F80))
        check('memory', windows, c['data_after'] + c['stack_after'])
    if kind == 'x87' or (kind in X87_KINDS and fault == 0):
        check('fcw', fcw, c['fcw_after']); check('fsw', status & c['x87_mask'], c['fsw_after'])
        check('tags', tags, c['tags_after']); check('st', st, c['st_after'])
    return diff

tot = collections.defaultdict(collections.Counter)
disagree, silent = [], collections.defaultdict(collections.Counter)
for cid, c in cases.items():
    kind = c['kind']
    tot[kind]['cases'] += 1
    if c.get('cpu') == 'profile': tot[kind]['left out (processor profile)'] += 1; continue
    what, payload = got.get(cid, ('not run', None))
    if what != 'row':
        tot[kind][what] += 1
        if what == 'no result': silent[payload][c['name'].split()[0]] += 1
        continue
    diff = differences(c, payload)
    tot[kind]['agree' if not diff else 'disagree'] += 1
    if diff: disagree.append((cid, c['name'], diff))
for kind in ('exec', 'fp', 'avx_fp', 'avx') + X87_KINDS:
    if kind in tot: print('%-10s %s' % (kind, dict(tot[kind])))
shown = int(args[2]) if len(args) > 2 else 15
for why, names in silent.items():
    print('no result, %s: %s' % (why, ', '.join('%s x%d' % (n, k) for n, k in names.most_common(shown))))
for d in disagree[:shown]: print('disagrees:', d)

KINDS = ('exec', 'fp', 'avx_fp', 'avx') + X87_KINDS
def cause(why):
    for text, short in (('ran out of fuel', 'evaluator fuel'), ('rail/memory', 'memory rail'), ('rail/cpu', 'CPU rail')):
        if text in why: return short
    return why
if record:
    COLS = ['cases', 'agree', 'disagree', 'no result', 'left out (processor profile)', 'not run']
    rows = collections.Counter()
    for cid, c in cases.items():
        what, payload = got.get(cid, ('not run', None))
        if c.get('cpu') != 'profile' and what == 'no result':
            rows[(c['kind'], c['name'].split()[0], cause(payload))] += 1
    with open(record[0], 'w') as f:
        f.write('# The hardware replay of x86isa.hthr: x86-hol %s, the observations under tests/.\n' % record[1])
        f.write('# Written by scripts/hol-import/run replay (compare_replay.py); not edited by hand.\n')
        f.write('# Untrusted evaluation: agreement is evidence about the translated model, not a proof.\n')
        f.write('\t'.join(['kind'] + COLS) + '\n')
        for kind in KINDS:
            if kind in tot: f.write('\t'.join([kind] + [str(tot[kind][c]) for c in COLS]) + '\n')
        f.write('# Cases without a result: kind, first word of the case name, cases, cause.\n')
        for (kind, word, why), n in sorted(rows.items(), key=lambda p: (KINDS.index(p[0][0]), p[0][1].lower(), p[0][2])):
            f.write('%s\t%s\t%d\t%s\n' % (kind, word, n, why))
        f.write('# Disagreements: case, name, what differs.\n')
        for cid, name, diff in disagree: f.write('%s\t%s\t%s\n' % (cid, name, ', '.join(diff)))
