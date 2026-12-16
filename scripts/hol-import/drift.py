"""What changed between two dumps of the same ISA: python3 -I drift.py <old.sexp[.xz]> <new.sexp[.xz]> [--names]

Reads only. Compares the datatypes (constructors and fields by name and type)
and the definitions and recursion equations (by their typed term) of every
theory both dumps hold, and prints, per theory, what was added, removed and
changed. A new instruction family shows up as constructors added to the
instruction datatype; a changed machine state as fields added to its record.
A definition whose term is the same once the types are rubbed out is counted
as retyped, not changed: a new type parameter on the machine state retypes
most of a model and changes little of it. What the datatype package derives
(field selectors and updates, case functions) is counted, not listed: the
datatype lines already say it. --names lists every definition instead of the
first few.
"""
import sys, os, lzma, json, collections, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sexp import parse_all, s

def untyped(t):
    """The term without the types of its constants and variables."""
    if isinstance(t, list):
        if t and t[0] in ('c', 'v'): return t[:2]
        return [untyped(x) for x in t]
    return t

DERIVED = re.compile(r'(.*?)(_BIJ|_CASE|_TY_DEF|_ABSREP|_CONS_def|_case_def|_size_def|MAP_def|REL_def|SET\d*_def)$')
def derived(name, datatypes):
    """Whether the datatype package wrote this definition (for one of `datatypes`)."""
    thy, n = name.split('$', 1)
    m = DERIVED.match(n)
    return n.startswith('recordtype_') or (m is not None and thy + '$' + m.group(1) in datatypes)

def load(path):
    forms = parse_all((lzma.open(path, 'rt') if path.endswith('.xz') else open(path)).read())
    sources = [s(f[1]) for f in forms if f[0] == 'source']
    types, defs, bare = {}, {}, {}
    for f in forms:
        if f[0] == 'datatype':
            ctors = collections.OrderedDict((s(c[1]).split('$', 1)[1], json.dumps(c[2])) for c in f[3][1:])
            types[s(f[1])] = (ctors, [s(x) for x in f[4][1:]])
        elif f[0] == 'definition' or (f[0] == 'theorem' and len(f) > 3):
            # a definition and the recursion equations proved for it can share a name
            defs.setdefault(s(f[1]), []).append(json.dumps(f[3]))
            bare.setdefault(s(f[1]), []).append(json.dumps(untyped(f[3])))
    return sources, types, defs, bare

def theory(name):
    return name.split('$', 1)[0]

def short(names, limit):
    names = sorted(n.split('$', 1)[1] for n in names)
    if limit is None or len(names) <= limit: return ', '.join(names)
    return ', '.join(names[:limit]) + ', … (%d more)' % (len(names) - limit)

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    limit = None if '--names' in sys.argv else 12
    (old_src, old_ty, old_def, old_bare), (new_src, new_ty, new_def, new_bare) = load(args[0]), load(args[1])
    for a, b in zip(old_src, new_src):
        print('source  %s' % a if a == b else 'source  %s\n     ->  %s' % (a, b))
    thys = sorted({theory(n) for n in list(old_ty) + list(new_ty) + list(old_def) + list(new_def)})
    quiet = []
    for t in thys:
        ot = {n for n in old_ty if theory(n) == t}; nt = {n for n in new_ty if theory(n) == t}
        od = {n for n in old_def if theory(n) == t}; nd = {n for n in new_def if theory(n) == t}
        lines = []
        if not od and not ot: lines.append('new theory: %d datatypes, %d definitions' % (len(nt), len(nd)))
        elif not nd and not nt: lines.append('theory gone: had %d datatypes, %d definitions' % (len(ot), len(od)))
        else:
            if nt - ot: lines.append('datatypes added: ' + short(nt - ot, None))
            if ot - nt: lines.append('datatypes removed: ' + short(ot - nt, None))
            for n in sorted(ot & nt):
                (oc, of), (nc, nf) = old_ty[n], new_ty[n]
                if oc == nc and of == nf: continue
                parts = []
                if of != nf:
                    add = [x for x in nf if x not in of]; gone = [x for x in of if x not in nf]
                    if add: parts.append('fields added: ' + ', '.join(add))
                    if gone: parts.append('fields removed: ' + ', '.join(gone))
                    if not add and not gone: parts.append('fields reordered')
                else:
                    add = [c for c in nc if c not in oc]; gone = [c for c in oc if c not in nc]
                    retyped = [c for c in nc if c in oc and nc[c] != oc[c]]
                    if add: parts.append('constructors added: ' + ', '.join(add))
                    if gone: parts.append('constructors removed: ' + ', '.join(gone))
                    if retyped: parts.append('arguments changed: ' + ', '.join(retyped))
                lines.append('datatype %s: %s' % (n.split('$', 1)[1], '; '.join(parts) or 'field types changed'))
            differs = {n for n in od & nd if old_def[n] != new_def[n]}
            groups = [('added', nd - od), ('removed', od - nd),
                      ('changed', {n for n in differs if old_bare[n] != new_bare[n]}),
                      ('retyped', {n for n in differs if old_bare[n] == new_bare[n]})]
            for what, names in groups:
                own = {n for n in names if not derived(n, ot | nt)}
                if own: lines.append('definitions %s (%d): %s' % (what, len(own), short(own, limit)))
            touched = sum(len([n for n in names if derived(n, ot | nt)]) for what, names in groups)
            if touched: lines.append('and %d that the datatype package derives' % touched)
        if lines:
            print('\n%s' % t)
            for l in lines: print('  ' + l)
        else:
            quiet.append(t)
    if quiet: print('\nunchanged: ' + ', '.join(quiet))

if __name__ == '__main__':
    main()
