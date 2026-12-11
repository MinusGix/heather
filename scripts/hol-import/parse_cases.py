"""Parse x86-hol exec observation cases (tests/x86ExecCases*Script.sml) into JSON.

Reads only; the SML files are treated as data.
"""
import json, re, sys, glob, os

HEX = r'0x([0-9a-fA-F]+)w'

def words(s):
    return [int(x, 16) for x in re.findall(HEX, s)]

def parse_file(path):
    text = open(path, encoding='utf-8').read()
    out = []
    pat = re.compile(r'\(\* ([^\n]*?) \*\)\nDefinition (\w+)_def\[nocompute\]:\n(.*?)\nEnd', re.S)
    for m in pat.finditer(text):
        name, ident, body = m.group(1), m.group(2), m.group(3)
        lists = re.findall(r'\[([^\]]*)\]', body)
        case = {'name': name, 'id': ident, 'file': os.path.basename(path)}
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
            post = re.search(r'\]\s*' + HEX + r'\s+' + HEX + r',\s*\[[^\]]*\],\s*\[[^\]]*\]\)\s*$', body)
            case['flags_after'] = int(post.group(1), 16)
            case['mask'] = int(post.group(2), 16)
            case['data_after'] = words(lists[6])
            case['stack_after'] = words(lists[7])
        else:
            f = re.search(r'Faulted (\w+)', body)
            case['outcome'] = 'fault:' + f.group(1)
        assert len(case['regs']) == 16, (ident, len(case['regs']))
        out.append(case)
    return out

if __name__ == '__main__':
    src, dst = sys.argv[1], sys.argv[2]
    cases = []
    files = sorted(glob.glob(os.path.join(src, 'x86ExecCases[0-9]*Script.sml')),
                   key=lambda p: int(re.search(r'Cases(\d+)', p).group(1)))
    for p in files:
        cases += parse_file(p)
    json.dump(cases, open(dst, 'w'))
    print(len(cases), 'cases;', sum(c['outcome'] == 'reached' for c in cases), 'reached;',
          sum(c['outcome'] != 'reached' for c in cases), 'faulted')
    single = [c for c in cases if c['outcome'] == 'reached' and c['rip'] == c['entry'] + len(c['bytes'])]
    print(len(single), 'reached with rip = entry + len(bytes) (straight-line candidates)')
