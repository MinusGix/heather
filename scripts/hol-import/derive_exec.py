#!/usr/bin/env python3
"""One equation per instruction, derived from a generated ISA module.

    derive_exec.py <module.hthr> <out.hthr>

`sq_execute_with` in a generated module is one `match` on the instruction, a
few hundred kilobytes on one line. A proof about one instruction wants that
instruction's arm and nothing else, so this writes, for every arm
`C(args) => body`, the theorem

    theorem sq_exec_<c>(<the executor's other parameters>, <args>):
        sq_execute_with(…, C(args), …) = body { refl }

with every parameter a variable. Nothing here is trusted: the text is cut
out of the module, and an equation that is not what the definition computes
does not check. An arm this cannot cut is an error, never a shorter file.
"""
import re
import sys


def split_top(text, sep=','):
    """Split at `sep` outside every bracket, `<…>` included (types only)."""
    out, depth, cur = [], 0, ''
    for ch in text:
        if ch in '(<{[':
            depth += 1
        elif ch in ')>}]':
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def matching(text, start):
    """Index of the bracket that closes the one at `start` (round, square or curly; `<` is an operator in terms)."""
    depth = 0
    for i in range(start, len(text)):
        if text[i] in '({[':
            depth += 1
        elif text[i] in ')}]':
            depth -= 1
            if depth == 0:
                return i
    raise SystemExit('unbalanced brackets from column %d' % start)


def snake(ctor):
    name = ctor[2:] if ctor.startswith('Sq') else ctor
    return re.sub(r'(?<=[a-z0-9])(?=[A-Z])', '_', name).lower()


def main():
    src_path, out_path = sys.argv[1], sys.argv[2]
    module = re.sub(r'\.hthr$', '', src_path.rsplit('/', 1)[-1])
    lines = open(src_path, encoding='utf-8').read().split('\n')

    fn = [l for l in lines if l.startswith('fn sq_execute_with')]
    if len(fn) != 1:
        raise SystemExit('%s: expected one sq_execute_with, found %d' % (src_path, len(fn)))
    fn = fn[0]
    m = re.match(r'fn sq_execute_with(<[^>]*>)?\(', fn)
    generics = m.group(1) or ''
    close = matching(fn, m.end() - 1)
    params = [p.split(':', 1) for p in split_top(fn[m.end():close])]
    params = [(n.strip(), t.strip()) for n, t in params]
    body = fn[close + 1:]
    m = re.match(r' → (.*?) \{ \(match (\w+) \{ ', body)
    if not m:
        raise SystemExit('%s: sq_execute_with is not one match on a parameter' % src_path)
    result, scrutinee = m.group(1), m.group(2)
    types = dict(params)
    if scrutinee not in types:
        raise SystemExit('%s: sq_execute_with matches on %s, which is not a parameter' % (src_path, scrutinee))
    open_brace = m.end() - 2
    arms_text = body[open_brace + 1:matching(body, open_brace)]

    ind = [l for l in lines if l.startswith('inductive %s ' % types[scrutinee])]
    if len(ind) != 1:
        raise SystemExit('%s: expected one inductive %s' % (src_path, types[scrutinee]))
    ind = ind[0]
    ctors = {}
    for c in split_top(ind[ind.index('{') + 1:ind.rindex('}')]):
        cm = re.match(r'(\w+)(?:\((.*)\))?$', c)
        ctors[cm.group(1)] = [a.split(':', 1)[1].strip() for a in split_top(cm.group(2))] if cm.group(2) else []

    # An arm starts where a constructor pattern and its arrow follow a comma outside every
    # bracket. (A comma inside `f<A, B>(…)` is outside every round bracket too, so the comma
    # alone does not mark an arm.)
    start = re.compile(r'(\w+)(\([^()]*\))? => ')
    arms, depth, begin = [], 0, 0
    for i, ch in enumerate(arms_text):
        if ch in '({[':
            depth += 1
        elif ch in ')}]':
            depth -= 1
        elif ch == ',' and depth == 0:
            am = start.match(arms_text, i + 2)
            if am and am.group(1) in ctors:
                arms.append(arms_text[begin:i].strip())
                begin = i + 2
    arms.append(arms_text[begin:].strip())

    declared = set(re.findall(r'^(?:fn|def|theorem) (\w+)', '\n'.join(lines), re.M))
    used = set(types) | set(re.findall(r'\w+', generics))
    seen, theorems = set(), []
    for arm in arms:
        pattern, rhs = arm.split(' => ', 1)
        pm = re.match(r'(\w+)(?:\((.*)\))?$', pattern)
        ctor = pm.group(1) if pm else None
        fields = split_top(pm.group(2)) if pm and pm.group(2) else []
        if ctor not in ctors or len(fields) != len(ctors[ctor]) or any(not re.fullmatch(r'\w+', f) for f in fields):
            raise SystemExit('%s: cannot cut the arm `%s`' % (src_path, pattern))
        if ctor in seen:
            raise SystemExit('%s: two arms for %s' % (src_path, ctor))
        seen.add(ctor)
        fields = ['w_%d' % k if f == '_' else f for k, f in enumerate(fields)]
        if set(fields) & used:
            raise SystemExit('%s: a field of %s is named like a parameter' % (src_path, ctor))
        name = 'sq_exec_' + snake(ctor)
        if name in declared:
            raise SystemExit('%s: %s is already declared' % (src_path, name))
        declared.add(name)
        binders = ', '.join('%s: %s' % (n, t) for n, t in params if n != scrutinee)
        binders += ''.join(', %s: %s' % (f, t) for f, t in zip(fields, ctors[ctor]))
        value = ctor + ('(' + ', '.join(fields) + ')' if fields else '')
        args = ', '.join(value if n == scrutinee else n for n, _ in params)
        theorems.append('theorem %s%s(%s):\n    sq_execute_with%s(%s) = %s { refl }'
                        % (name, generics, binders, generics, args, rhs))
    missing = [c for c in ctors if c not in seen]
    if missing:
        raise SystemExit('%s: no arm for %s' % (src_path, ', '.join(missing)))

    head = ['// Generated by scripts/hol-import (derive_exec.py) from %s.hthr: one equation per arm of' % module,
            '// `sq_execute_with`, each checked by the kernel against the definition it restates. Do not edit.']
    head += [l for l in lines[:20] if l.startswith('// ') and not l.startswith('// Generated')]
    imports = [l for l in lines if re.match(r'import \w+;$', l)] + ['import %s;' % module]
    with open(out_path, 'w', encoding='utf-8') as out:
        out.write('\n'.join(head + imports + [''] + theorems) + '\n')
    print('%s: %d equations (%d constructors of %s)' % (out_path.rsplit('/', 1)[-1], len(theorems), len(ctors), types[scrutinee]))


if __name__ == '__main__':
    main()
