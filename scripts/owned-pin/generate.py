"""Emit untrusted Heather proof terms for linked solver routines.

The frontend supplies routine names, loop state labels and source tests.
The builder recognizes materialized flags and direct short-circuit
branches in the reflected program. The kernel checks the
complete source call and actual IR against the same constructed trace.
Run a client with --check to compare without updating the source.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import deque
from dataclasses import dataclass
from pathlib import Path


def parse(s):
    """Read one value in the evaluator's constructor notation."""
    toks = deque(re.findall(r'\w+|[\[\]()]', s))

    def node():
        op = toks.popleft()
        if op == '[':
            r = []
            while toks[0] != ']':
                r.append(node())
            toks.popleft()
            return r
        elif op == '(' or (toks and toks[0] == '('):
            if op != '(':
                toks.popleft()
            r = [op]
            while toks[0] != ')':
                r.append(node())
            toks.popleft()
            return r
        return op
    return node()


def read(s):
    """Extract the all-word, single-buffer subset from a reflected List<Func>."""
    fs = []
    for i, x in enumerate(s.split('Func(sig := Sig(')[1:]):
        x = re.sub(r'Param\(code := SNamed\(0\), mode := By(Read|Write)\)', lambda m: m[1][0], x)
        x = x.replace('Param(code := SWord(WBits(64)), mode := ByTake)', 'T')
        x = x.replace('Result(code := SWord(WBits(64)), origin := OFresh)', 'r')
        x = re.sub(r'Place\(root := (\w+\(\d+\)), steps := ', r'(\1, ', x)
        x = x.replace('Lit(WBits(64), ', 'Lit(')
        x = re.sub(r'(Arg|Loc)\((\d+)\)', lambda m: m[1][0] + m[2], x)
        m = re.match(r'params := \[([RWT, ]*)\], results := \[([r, ]*)\]\), body := (.*)', x)
        if not m:
            raise ValueError(f'unsupported signature at slot {i}: {x[:200]}')
        ps = ''.join(m[1].split(', '))
        nr = m[2].count('r')
        calls = [int(k) for k in re.findall(r'Call\((\d+),', x)]
        fs.append((ps, nr, calls, parse(m[3])))
    return fs


def conj(xs):
    a = 'trivial'
    for p in reversed(xs):
        a = '⟨' + p + ',' + a + '⟩'
    return a


def args(ps, xs):
    values = [call('read_word' if p == 'T' else 'write_result', [x]) for p, x in zip(ps, xs, strict=True)]
    return '[' + ','.join(values) + ']'


def emitop(x, y, op):
    match op:
        case ['PShr', n]:
            return 'through(' + x + ',λ a=>a >> ' + n + ')'
        case ['PShl', n]:
            return 'through(' + x + ',λ a=>a << ' + n + ')'
        case 'PXor':
            s = 'a.bxor(b)'
        case 'TEq':
            s = 'a.eq_bit(b)'
        case 'TLt':
            s = 'a.unsigned_lt_bit(b)'
        case _:
            s = 'a' + dict(PAdd='+', PSub='-', PMul='*', PAnd=' & ', POr=' | ')[op] + 'b'
    return f'together({x},{y},λ a b=>{s})'


@dataclass
class Routine:
    """Connect one IR index to its typed source entry or lifted loop.

    argv is in IR order. The word buffer is named buf. For a loop,
    fields are in State constructor order, index names the counter and
    end names the bound for an increasing counter. A descending fuel
    loop has no end. guards is the source comparison order from the
    declaration. neg lists one-based inverted joins, excluding the
    access guards, in preorder. flags overrides the inferred test tree
    at ambiguous joins (None keeps a word test). For a missing unfolding
    equation, measured asks for a proof via the measured recursor.
    """
    name: str
    argv: str
    fields: str = ''
    index: str = ''
    end: str = ''
    neg: tuple = ()
    measured: bool = False
    flags: dict | None = None
    guards: str | None = None

    def setup(self, idx, info, prefix):
        self.idx = idx
        self.ps, self.nr, self.calls, self.ast = info
        self.flds = self.fields.split()
        self.vars = self.argv.split()
        if len(self.ps) != len(self.vars) or any((c not in 'WRT' for c in self.ps)):
            raise ValueError(f'unsupported parameters for {idx} {self.name}: {self.ps}')
        if self.ps.count('W') + self.ps.count('R') > 1:
            raise ValueError('only one buffer is supported')
        self.mut = 'W' in self.ps
        self.ptr = next((j for j, p in enumerate(self.ps) if p != 'T'), None)
        self.fn = prefix + self.name.replace('::', '_')
        self.type = 'List<u64>' if self.mut else 'u64'
        self.loop = bool(self.index)
        if self.loop:
            if len(self.flds) > 1:
                self.type = self.name[:-3] + 'State'
        elif self.mut:
            self.type = 'Mutated<List<u64>,' + ('u64' if self.nr else 'True') + '>'
        self.encode = self.fn + '_out'
        self.valid = self.fn + '_sized'

    def out(self):
        if self.loop:
            ys = ['s.' + f if len(self.flds) > 1 else 's' for f in self.flds]
            if self.mut:
                b = self.flds.index('buf')
                ys.append(ys.pop(b))
        elif self.mut:
            ys = (['s.value'] if self.nr else []) + ['s.after']
        else:
            ys = ['s']
        raw = args('T' * self.nr + ('W' if self.mut else ''), ys)
        valid = 'Sized(' + ys[-1] + ')' if self.mut else 'True'
        return (f'fn {self.encode}(s:{self.type}) → BudgetData() {{ {raw} }}\n'
                f'fn {self.valid}(s:{self.type}) → Type {{ {valid} }}')

    def model(self):
        vals = ','.join((('buffer_arg' if p != 'T' else 'word_arg') + f'(data,{j})' for j, p in enumerate(self.ps)))
        return f'{self.encode}({self.name}({vals}))'

    def header(self, world):
        params = ','.join((x + ':' + ('u64' if p == 'T' else 'List<u64>') for x, p in zip(self.vars, self.ps)))
        if self.ptr is not None:
            params += ',fits:Sized(buf)'
        ir = f'{world}({self.idx},{args(self.ps, self.vars)})'
        return (f'theorem {self.fn}({params}):\n'
                f'    Relates<{self.type}>({self.encode},{self.valid},{ir},{call(self.name, self.vars)})')


@dataclass
class Var:
    n: str
    buf: bool = False
    flag: bool | int | tuple | None = None

    @property
    def term(self):
        return self.n + ('.value' if self.buf else '')

    def at(self, tag='ir'):
        return self.term + '.' + tag


def exits(t):
    match t[0]:
        case 'Ret' | 'Jump':
            return True
        case 'Yield':
            return False
        case 'Do':
            return exits(t[2])
        case 'Join':
            return exits(t[2]) or exits(t[3]) or exits(t[4])


def call(fn, xs):
    return fn + '(' + ','.join(xs) + ')'


def joined_flag(k, y, n, tests):
    """Invert the frontend's flag_yield_arm for a short-circuit tree.

    Leaves are literal bits. An integer denotes a previous comparison,
    possibly negated. Match repeated fallbacks by resolved operands. Build
    runs of one connective in the source parser's left-associative order.
    """
    def combine(op, first, rest):
        if isinstance(rest, tuple) and rest[0] == op:
            return op, combine(op, first, rest[1]), rest[2]
        return op, first, rest

    if y is None or n is None:
        return None
    if isinstance(y, bool) and isinstance(n, bool):
        return None if y == n else k if y else -k
    if isinstance(y, bool):
        return combine('|', k, n) if y else combine('&', -k, n)
    if isinstance(n, bool):
        return combine('&', k, y) if not n else combine('|', -k, y)

    def same(a, b):
        return (type(a) is int and type(b) is int and (a < 0) == (b < 0)
                and abs(a) in tests and tests[abs(a)] == tests.get(abs(b)))

    # (a && b) || c tests c on both failures. (a || b) && c is
    # dual. Keep the first occurrence for the source proof.
    match y, n:
        case ('|', b, c), d if same(c, d):
            return '|', ('&', k, b), c
        case c, ('&', b, d) if same(c, d):
            return '&', ('|', k, b), c
    return None


def short_test(test, refs, ty='u64'):
    """Rebuild a short-circuit tree from one-based join indices."""
    if isinstance(test, int) and test != 0:
        if abs(test) not in refs:
            raise ValueError(f"flag refers to unavailable join {abs(test)}")
        name = refs[abs(test)]
        return f'atom_test<{ty}>({name})' + ('.neg()' if test < 0 else '')
    op, lhs, rhs = test
    method = {'&': 'both', '|': 'either'}[op]
    return f'{short_test(lhs, refs, ty)}.{method}({short_test(rhs, refs, ty)})'


def measured(f):
    """Create the equation for a lifted loop without an emitted unfolding lemma.

    The generated helper ::rec may only be named after the owned declaration
    has expanded. A second Heather generation step sees those access points.
    """
    if not f.loop:
        raise ValueError(f"expected a lifted loop, got {f.name}")
    count_up = bool(f.end)
    counter = f.index
    step = counter + ('+1' if count_up else '-1')
    remaining = f'({f.end}-{counter})' if count_up else counter
    smaller = f'({f.end}-({step}))' if count_up else f'({step})'
    budget = remaining + '.toNat()'
    fixed = [f.end, counter] if count_up else [counter]
    roles = dict(zip(f.vars, f.ps))

    def sig(x):
        return x + (':u64' if roles[x] == 'T' else ':List<u64>')

    new = [step if x == counter else x for x in f.vars]
    picks = [i + 1 for i, x in enumerate(f.vars) if x not in fixed] + [len(f.vars) + 1]
    back = f.fn + '_back'
    lemma = f.fn + '_unfold'
    params = [sig(x) for x in fixed] + ['{' + sig(x) + '}' for x in f.vars if x not in fixed]
    params += ['{proof:' + smaller + '.toNat()<' + budget + '}']
    rule = 'advanced' if count_up else 'decreased'
    rec = f.name + '::rec'
    body = f.name + '::body'
    caller = call(f.name, f.vars)
    tail = f.vars + [f'Nat::lt_succ_self({budget})']
    direct = 'λ ' + ' '.join(f.vars) + ' _=>' + caller
    statements = {
        back: [
            'theorem ' + call(back, params) + ':',
            call(rec, [budget] + new + ['proof']) + '=' + call(f.name, new) + ' {',
            call(f'{rule}<{f.type}>', fixed + ['λ steps q=>' + call(rec, ['steps'] + new + ['q']), 'proof']),
            '}',
        ],
        lemma: [
            'theorem ' + call(lemma, [sig(x) for x in f.vars]) + ':',
            call(body, [budget, call(rec, [budget])] + tail) + '=',
            call(body, [budget, direct] + tail) + ' {',
            f'by apply(measure_cases,intro(guard_using(16,@{call(back, fixed)},{picks})))',
            '}',
        ],
    }
    helper = f.fn + '_equation'
    declarations = []
    for name, lines in statements.items():
        text = ' ++\n            '.join(f'"{line} "' for line in lines)
        declarations.append(f'        source_decl("{name}",\n            {text})')
    contents = ',\n'.join(declarations)
    return f'fn {helper}() → Tac<List<Decl>> {{\n    pure([\n{contents},\n    ])\n}}\n\ngenerate {helper}();\n\n'


def lifted_layout(name, variables, sig):
    """Infer a counted loop or a decreasing word budget from the outer join."""
    modes, nr, _, body = sig
    outputs = nr + modes.count('W')
    if outputs == 0:
        raise ValueError(f"{name}: expected at least one loop state result")
    match body:
        case ['Join', ['TLt', index, bound], _, _, _]:
            ascending = True
        case ['Do', ['Lit', '0'], ['Join', ['TLt', 'L0', index], _, _, _]]:
            ascending = False
            bound = None
        case _:
            raise ValueError(f"{name}: expected i < end or 0 < fuel as the loop guard")

    def param(var):
        if not re.fullmatch(r'A\d+', var):
            raise ValueError(f"{name}: expected a parameter in the loop guard, got {var}")
        i = int(var[1:])
        if i >= len(variables) or modes[i] != 'T':
            raise ValueError(f"{name}: loop guard parameter {var} is not a word")
        return variables[i]

    counter, end = param(index), param(bound) if ascending else ''
    if ascending and counter != variables[-1]:
        raise ValueError(f"{name}: counted loop must have a trailing index")
    fields = variables[:-1] if ascending else variables
    fields = fields[-outputs:]
    if len(fields) != outputs or ('W' in modes) != ('buf' in fields):
        raise ValueError(f"{name}: ambiguous loop state layout {fields} for {outputs} results")
    if not ascending and counter not in fields:
        raise ValueError(f"{name}: decreasing fuel {counter} missing from the loop state")
    return ' '.join(fields), counter, end


def infer(rows, ir, guards):
    """Recover unambiguous runtime-word signatures. Unsupported layouts are rejected."""
    if len(rows) != len(ir):
        raise ValueError(f"expected {len(ir)} reflected labels, found {len(rows)}")
    if len(guards) != len(rows):
        raise ValueError("wrong number of source guard layouts")
    known = set()
    routines = {}
    for i, (row, sig) in enumerate(zip(rows, ir)):
        kind, name, *names = row
        if kind not in {'fn', 'loop', 'rec'} or name in known:
            raise ValueError(f"unknown or ambiguous routine {name} in slot {i}")
        known.add(name)
        modes, nr, _, _ = sig
        if not names or len(names) != len(modes) or len(names) != len(set(names)):
            raise ValueError(f"{name}: expected {len(modes)} distinct labels, found {names}")
        for mode, arg in zip(modes, names):
            if (mode != 'T') != (arg == 'buf'):
                raise ValueError(f"{name}: expected a single word buffer named buf")
        if kind == 'fn':
            if nr != 1 and not (nr == 0 and 'W' in modes):
                raise ValueError(f"{name}: expected a word result or a mutable buffer procedure")
            shape = ()
        else:
            shape = lifted_layout(name, names, sig)
        routines[i] = Routine(name, ' '.join(names), *shape, measured=(kind == 'rec'), guards=guards[i])
    return routines


def discover(run, dest, source, entry):
    # Check source carriers before the IR loses signedness and sequence
    # element types. Keep discovery out of the delivered solver file.
    dest.write_text(
        'import owned_pin_layout;\n' + source +
        f'\ngenerate pin_discover("{entry}", solver := True);\n')
    raw = run('eval', '--type', 'SolverLayout', dest,
              f'SolverLayout({entry}::pin_layout,{entry}::pin_guards,owned::program_fns({entry}::program))', capture=True)
    match = re.search(r'^SolverLayout\(names := (\[.*?\]), guards := (\[.*?\]), program := ', raw, re.MULTILINE)
    if not match:
        raise ValueError(f"missing pin layout for {entry}")
    ir = read(raw)
    return ir, infer(json.loads(match[1]), ir, json.loads(match[2]))


def align_guards(name, source, tests, groups, links=None):
    """Match the whole source preorder against the reflected joins.

    A numeric if followed by an equality can look exactly like a
    materialized short-circuit condition. Consume a group only at a
    compound source test. Each other source test consumes one join.
    """
    start = 1
    inverted, numeric, routes = [], {}, {}
    by_start = {}
    for end, first in groups.items():
        if not 1 <= first < end <= len(tests) or first in by_start:
            raise ValueError(f"{name}: ambiguous compound test at join {first}")
        if any(a < first < b < end or first < a < end < b for a, b in by_start.items()):
            raise ValueError(f"{name}: crossing compound tests at join {first}")
        by_start[first] = end
    for token in source:
        if token == 'c':
            if links and start in links:
                # Direct branches may share a failure destination, as in
                # p && !q && !r. Each shared comparison has one polarity.
                path = routes[start] = []
                while start in links:
                    if links[start] is None:
                        raise ValueError(f"{name}: ambiguous destinations at join {start + 1}")
                    first, second = links[start]
                    if not path:
                        path.append(first)
                    if first != path[-1]:
                        raise ValueError(f"{name}: conflicting destinations at join {start}")
                    path.append(second)
                    start += 1
            else:
                if start not in by_start:
                    raise ValueError(f"{name}: no compound test at join {start}")
                # A nested flag can itself be the first test of a larger tree.
                while start in by_start:
                    start = by_start[start]
            start += 1
            continue
        if token not in 'elEL' or tests[start - 1:start] != token.lower():
            raise ValueError(f"{name}: source guard {token!r} does not match IR join {start} in {tests!r}")
        if token.isupper():
            inverted.append(start)
        if start in groups:
            numeric[start] = None
        start += 1
    if start != len(tests) + 1:
        raise ValueError(f"{name}: unmatched IR guards at join {start} in {tests!r}")
    return tuple(inverted), numeric, routes


class Builder:
    """Emit one proof per routine, sharing the original node numbers.

    Each instruction binds a typed pair linking IR and source. Calls
    contribute obligations on the raw arguments. Jumps check the next
    state. Branches ending in a yield resume the continuation at its
    yielded values, just as Body.mean does.
    """

    def __init__(self, funcs, entry, prefix):
        self.fs = funcs
        self.entry = entry
        self.uses_flags = False
        self.uses_join = False
        self.paths = {}
        self.folded = {}
        self.pfx = prefix
        self.total = prefix + 'total()'
        self.fn = prefix + 'program()'
        self.world = prefix + 'world()'

    def let(self, exp, hint='v', buf=False):
        self.num += 1
        n = hint + str(self.num)
        self.bindings.add(n)
        self.lines.append(f'let {n}={exp};')
        return Var(n, buf)

    def apply(self, h, vs):
        args = [v.at() for v in vs]
        if h.ptr is not None:
            args.append(vs[h.ptr].n + '.ir_fits()')
        check = self.let(call(h.fn, args), 'proof')
        self.needs.append('sym(' + check.n + '.left)')
        a = 'through(' + vs[0].term + ',' + h.name + ')'
        for v in vs[1:]:
            a = 'paired_apply(' + a + ',' + v.term + ')'
        ans = self.let(a, 'answer')
        if h.loop:

            def get(x):
                return ans.n if len(h.flds) == 1 else f'through({ans.n},λ y=>y.{x})'
            outs = [self.let(get(x)) for x in h.flds if x != 'buf']
            if h.mut:
                outs.append(self.let('paired_buffer(' + get('buf') + ',' + check.n + '.right)', 'out', True))
            return outs
        if not h.mut:
            return [ans]
        out = self.let(f'paired_buffer(through({ans.n},λ y=>y.after),{check.n}.right)', 'out', True)
        return ([self.let(f'through({ans.n},λ y=>y.value)')] if h.nr else []) + [out]

    def walk(self, t, env, yk=None):
        ag, loc = (env[0][:], env[1][:])

        def get(x):
            return (ag if x[0] == 'A' else loc)[int(x[1:])]
        while t[0] == 'Do':
            _, s, t = t
            op, *a = s
            outs = []
            match op:
                case 'Lit' | 'WordLit':
                    lit = a[-1].removesuffix('u64')
                    outs = [Var(f'fixed({lit}u64)', flag={'0': False, '1': True}.get(lit))]
                case 'Op':
                    outs = [self.let(emitop(get(a[1]).n, get(a[2]).n, a[0]))]
                case 'Call':
                    outs = self.apply(self.fs[int(a[0])], [get(v) for v in a[1]])
                case 'Back':
                    r = a[0][1]
                    v = get(a[1])
                    (ag if r[0] == 'A' else loc)[int(r[1:])] = v
                case 'Death':
                    pass
                case 'Len':
                    b = get(a[0][1])
                    if not (t[0] == 'Join' and t[1][0] == 'TLt' and t[1][2] == 'L0'
                            and t[2][0] == 'Do' and t[2][1][0] in ('Read', 'Write')):
                        loc = [self.let(f'through({b.term},λ xs=>xs.len_u64())')] + loc
                        continue
                    x = t[1][1]
                    idx = ag[int(x[1:])] if x[0] == 'A' else loc[int(x[1:]) - 1]
                    yes = t[2][1]
                    if yes[0] == 'Read':
                        outs = [self.let(f'{b.n}.load({idx.n},0)', 'read')]
                    elif yes[0] == 'Write':
                        y = yes[2]
                        v = ag[int(y[1:])] if y[0] == 'A' else loc[int(y[1:]) - 1]
                        outs = [self.let(f'{b.n}.store({idx.n},{v.n})', 'out', True)]
                    else:
                        raise ValueError(t)
                    outs.insert(0, Var('LEN'))
                    t = t[4]
                case _:
                    raise NotImplementedError(s)
            loc = outs[::-1] + loc
        if t[0] == 'Ret':
            return self.ret([get(v) for v in t[1]])
        if t[0] == 'Jump':
            return self.jump([get(v) for v in t[1]])
        if t[0] == 'Yield':
            vs = [get(v) for v in t[1]]
            return vs if not yk else yk(vs)
        _, test, yes, no, rest = t
        self.joins += 1
        k = self.joins
        if test[0] not in ('TEq', 'TLt'):
            raise ValueError(f"{self.f.name}: unsupported comparison {test[0]} at join {k}")
        self.comparisons += 'e' if test[0] == 'TEq' else 'l'
        # The frontend tests a materialized flag by comparing it with 1.
        # A single literal choice may also be a user-written numeric if.
        flag = loc[1].flag if test == ['TEq', 'L1', 'L0'] and loc[0].flag is True else None
        flag = (self.f.flags or {}).get(k, flag if isinstance(flag, tuple) else None)
        if flag is not None:
            self.uses_flags = True
            tree = short_test(flag, self.references)
            first = flag
            while isinstance(first, tuple):
                first = first[1]
            self.groups[k] = abs(first)
            c = self.let(f'flag_test({tree})', 'test')
        else:
            atom = (get(test[1]).n, get(test[2]).n, test[0])
            if k not in self.special:
                self.tests[k] = atom
            c = self.let(emitop(*atom), 'test')
        reverse = k in self.f.neg
        if k in self.special:
            c = self.let(self.special[k](c, ag, loc), 'condition')
        self.references[k] = c.n
        if exits(yes) or exits(no):
            follow = lambda vs: self.walk(rest, (ag, vs[::-1] + loc), yk)
            y = self.walk(yes, (ag, loc), follow)
            n = self.walk(no, (ag, loc), follow)
            if reverse and self.f.loop:
                y, n = (n, y)
            return self.branch(k, c, y, n, reverse)
        y = self.walk(yes, (ag, loc))
        n = self.walk(no, (ag, loc))
        if reverse:
            y, n = (n, y)
        vals = self.merge(k, c, y, n, reverse)
        return self.walk(rest, (ag, vals[::-1] + loc), yk)

    def joined(self, k, result, y, n):
        """Record a possible conjunction of two adjacent comparisons.

        Both failure arms must return the same resolved values. For a
        pair, the outer success arm must yield both projections in order.
        The source distinguishes ordinary nested ifs from conjunctions.
        """
        self.arms[result] = (k, y, n)
        if self.paths:  # Replaying a choice made during guard alignment.
            return
        for test, cont, fallback in ((k, y, n), (-k, n, y)):
            inner = self.arms.get(cont)
            if not inner or inner[0] != k + 1:
                continue
            j, a, b = inner
            # Never absorb a materialized flag or a custom comparison.
            if k not in self.tests or j not in self.tests:
                continue
            for index, other in ((j, b), (-j, a)):
                if self.answers.get(fallback, fallback) != self.answers.get(other, other):
                    continue
                # Ambiguous polarity matters only if the source asks
                # for a compound guard. Ordinary nested ifs remain valid.
                self.links[k] = None if k in self.links else (test, index)

    def route(self, ty, tests):
        first, *rest = tests
        for i in rest:
            first = ('&', first, i)
        return short_test(first, self.references, ty)

    def pair(self, k, y, n, reverse):
        """Select a packed pair before projecting its update values."""
        buffered = y[1].buf
        if y[0].buf or n[0].buf or n[1].buf != buffered:
            raise ValueError(f"unexpected pair in {self.f.name} at join {k}")
        self.uses_join = True
        if k in self.folded:
            return y if self.folded[k] > 0 else n
        tests = self.paths.get(k, [-k if reverse else k])
        if k in self.paths and tests[0] < 0:
            y, n = n, y
        ty = 'Mutated<u64,List<u64>>' if buffered else 'Mutated<u64,u64>'
        helper = 'short_update' if buffered else 'short_pair'
        args = ','.join(v.n for v in y + n)
        pair = self.let(f'{helper}({self.route(ty, tests)},{args})', 'pair')
        a, b = pair.n + '.after', pair.n + '.value'
        self.joined(k, (a, b), (y[0].n, y[1].n), (n[0].n, n[1].n))
        return [Var(a), Var(b, buffered)]

    def merge(self, k, c, y, n, reverse):
        """Pair source-order yields and return bindings in result order."""
        if len(y) != len(n):
            raise ValueError((k, y, n))
        if len(y) == 2:
            return self.pair(k, y, n, reverse)
        vals = []
        for a, b in zip(y, n):
            if a.buf:
                x = self.let(f'select_buffer({c.n},{a.n},{b.n},negated:={reverse})', 'merged', True)
            elif reverse:
                x = self.let(f'chosen_not({c.n},{a.n},{b.n})')
            else:
                x = self.let(f'chosen({c.n},{a.n},{b.n})')
                x.flag = joined_flag(k, a.flag, b.flag, self.tests)
            vals.append(x)
        return vals

    def branch(self, k, c, y, n, neg):
        if self.f.loop:
            return self.let(f'branch_at(next,{self.f.encode},{self.f.valid},{c.n},{y.n},{n.n},negated:={neg})', 'edge')
        if self.f.mut and (not self.f.nr):
            return self.let(f'select_buffer({c.n},{y.n},{n.n},negated:={neg})', 'merged', True)
        if self.f.mut:
            return self.let(f'result_branch({c.n},{y.n},{n.n},negated:={neg})', 'branch')
        if k in self.paths:
            tests = self.paths[k]
            value, other = (y.n, n.n) if tests[0] > 0 else (n.n, y.n)
            for index in tests[1:]:
                _, a, b = self.arms[value]
                value = a if index > 0 else b
            self.uses_flags = True
            route = self.route('BudgetData()', tests)
            return self.let(f'short_result(word_return,{route},{value},{other})', 'branch')
        v = self.let(f'branching(word_return,{c.n},{y.n},{n.n},negated:={neg})', 'branch')
        self.joined(k, v.n, y.n, n.n)
        return v

    def ret(self, vs):
        f = self.f
        if not f.loop:
            if f.mut and (not f.nr):
                return vs[-1]
            if f.mut:
                return self.let(f'{vs[-1].n}.end_call({vs[0].n})', 'result')
            v = self.let('returned(word_return,' + vs[0].n + ')', 'result')
            self.answers[v.n] = vs[0].n
            return v
        d = dict(zip([j for j in f.flds if j != 'buf'] + (['buf'] if f.mut else []), vs))
        st = [d[j] for j in f.flds]
        data = st[0].term
        if len(st) > 1:
            data = 'through(' + st[0].term + ',' + f.type + ')'
            for v in st[1:]:
                data = 'paired_apply(' + data + ',' + v.term + ')'
        fit = d['buf'].n + '.fits' if f.mut else 'trivial'
        return self.let(f'stop_at(next,{f.encode},{f.valid},returned({f.encode},{data}),{fit})', 'exit')

    def jump(self, vs):
        f = self.f
        d = dict(zip(f.vars, vs))
        state = [d[v].at('src') for v in self.state]
        if f.ptr is not None:
            state.append(d['buf'].n + '.fits')
        init = call(self.st, state)
        data = args(f.ps, [v.at() for v in vs])
        self.needs.append(f'jump_fact({self.world},{f.idx},{data})')
        agree = 'through(' + vs[0].term + ',' + self.pack + ')'
        for v in vs[1:]:
            agree = 'paired_apply(' + agree + ',' + v.term + ')'
        return self.let(f'again_at(next,{f.encode},{f.valid},{data},{init},{agree}.same)', 'edge')

    def call_evidence(self):
        """Build the model's call obligations independently of its type.

        A client may instead check the nested pairs in place by returning
        conj(self.needs), if conversion of the inferred type costs more.
        """
        if not self.f.calls:
            return 'trivial'
        facts = 'no_calls()'
        for req in reversed(self.needs):
            facts = f'call_facts({req},{facts})'
        self.lines.append('let facts=' + facts + ';')
        return 'facts'

    def derive(self, i, special=None):
        """Collect joins using the ordinary emitter before choosing polarity."""
        f = self.fs[i]
        self.paths = {}
        self.folded = {}
        previous = self.uses_flags
        code = self.code(i, special)
        if f.guards is None:
            return code
        src = f.guards
        if f.loop:
            if not src.startswith('l'):
                raise ValueError(f"{f.name}: no source loop guard")
            src = src[1:]
        neg, flags, self.paths = align_guards(f.name, src, self.comparisons, self.groups, self.links)
        self.folded = {abs(j): j for path in self.paths.values() for j in path[1:]}
        if not neg and not flags and not self.folded:
            return code
        f.neg, f.flags = neg, flags
        self.uses_flags = previous
        return self.code(i, special)

    def code(self, i, special=None):
        f = self.f = self.fs[i]
        self.lines = []
        self.bindings = set()
        self.needs = []
        self.num = 0
        self.joins = 0
        self.references = {}
        self.tests = {}
        self.groups = {}
        self.arms = {}
        self.answers = {}
        self.links = {}
        self.comparisons = ""
        self.special = special or {}
        ty = f.type
        enc = f.encode
        val = f.valid
        world = self.world
        prefix = (measured(f) if f.measured else '') + f.out() + '\n'
        sig = lambda x, p: x + ':' + ('u64' if p == 'T' else 'List<u64>')
        fit = 'fits'
        xs = f.vars[:]
        if f.loop:
            self.st = f.fn + '_state'
            self.state = [x for x in xs if x != f.index and x != f.end]
            ptr = f.ptr is not None
            self.pack = f.fn + '_pack'
            params = [sig(x, p) for x, p in zip(xs, f.ps)]
            fields = [p for p, x in zip(params, xs) if x in self.state]
            if ptr:
                fields.append('fits:Sized(buf)')
            prefix += 'fn ' + call(self.pack, params) + ' → BudgetData() { ' + args(f.ps, xs) + ' }\n'
            prefix += 'record ' + self.st + ' { ' + ','.join(fields) + ' }\n'
            xs = ['s.' + x if x in self.state else 'i0' if x == f.index else x for x in xs]
            fit = 's.fits'
        header = f.header(world) + ' {\n'
        if f.loop:
            down = not bool(f.end)
            end = f.end or '0'
            nextidx = 'i0-1' if down else 'i0+1'
            vals = [xs[f.vars.index(k)] for k in f.flds]
            stop = call(ty, vals) if len(vals) > 1 else vals[0]
            init = call(self.st, self.state + (['fits'] if ptr else []))
            header += f"""    let inputs:{self.st} → u64 → BudgetData()=λ s i0=>{call(self.pack, xs)};
    let run:{self.st} → u64 → {ty}=λ s i0=>{call(f.name, xs)};
    let stop:{self.st} → u64 → {ty}=λ s i0=>{stop};
    let step:((s:{self.st}) → (i0:u64) → VerifiedStep<{self.st},{ty}>(
        {self.fn},{i},{down},{end},inputs,run,stop,{enc},{val},s,i0))=λ s i0=>{{
        let next:{self.st} → BudgetData()=λ t=>inputs(t,{nextidx});
"""
        if f.ptr is not None:
            self.lines.append(f'let b0=initial({xs[f.ptr]},{fit});')
        ag = [Var('fixed(' + x + ')') if p == 'T' else Var('b0', True) for x, p in zip(xs, f.ps)]
        if f.loop:
            t = f.ast
            while t[0] == 'Do':
                if t[1][0] != 'Lit':
                    raise ValueError(f'unsupported loop guard in {f.name}')
                t = t[2]
            if t[0] != 'Join':
                raise ValueError(f'missing loop guard in {f.name}')
            z = self.walk(t[2], (ag, []))
        else:
            z = self.walk(f.ast, (ag, []))
        unknown = (set(f.neg) | set(f.flags or {})) - self.references.keys()
        if unknown:
            raise ValueError(f"{f.name}: missing joins {sorted(unknown)}")
        inv = '⟨refl,' + conj([fit if p != 'T' else 'word_positive()' for p in f.ps]) + '⟩'
        model = world
        if f.calls:
            tree = f'{world}(g,data)'
            for j in dict.fromkeys(f.calls):
                tree = 'if g.same(' + str(j) + ') { ' + self.fs[j].model() + ' } else { ' + tree + ' }'
            self.lines.append('let model:Callees(read_tys())=λ g data=>' + tree + ';')
            model = 'model'
        needs = self.call_evidence()
        if f.loop:
            ck = 'refl' if not f.calls else f'model_denotes(read_schema(),{self.fn},{i},inputs(s,i0),{model},{needs})'
            unfold = (f.fn if f.measured else f.name) + '_unfold'
            self.lines.append(f"VerifiedStep({z.n},{call(unfold, xs)},{ck})")
            ready = 's.fits' if f.mut else 'trivial'
            result = header + '\n'.join(('        ' + l for l in self.lines)) + '\n    };\n'
            result += (f'    checked_loop<{self.st},{ty}>({self.fn},{self.total},{i},{down},{end},'
                       f'inputs,run,stop,{enc},{val},λ s _=>{inv},λ s _=>{ready},step,{init},{f.index})\n}}')
        else:
            self.lines.append(f'let actual_call=checked_calls(read_schema(),{self.fn},{self.total},{i},'
                              f'{args(f.ps, xs)},{inv},{model},{needs});')
            if f.mut and (not f.nr):
                self.lines.append(f'⟨trans(actual_call,cong_fn(buffer_answer,{z.n}.value.same)),{z.n}.fits⟩')
            elif not f.mut:
                self.lines.append(f'⟨trans(actual_call,{z.n}.same),trivial⟩')
            else:
                self.lines.append(f'⟨trans(actual_call,{z.n}.ans.same),{z.n}.fits⟩')
            result = header + '\n'.join(('    ' + l for l in self.lines)) + '\n}'
        return prefix + result + '\n'

    def compact(self, proof):
        """Share identical lets and discard outputs no later proof uses.

        Limit this to the straight-line bindings emitted by let(), inside
        this theorem. The body is already patched, so a solver-specific
        rule still sees every original instruction and variable number.
        Source declarations, function names and field labels stay intact.
        """
        if self.bindings.intersection(self.f.vars):
            return proof
        start, sep, body = proof.partition('theorem ' + self.f.fn + '(')
        if not sep:
            return proof
        name = re.compile(r'(?<![.:])\b[a-zA-Z_]\w*\d+\b')
        values, aliases, rows = {}, {}, []
        for row in body.splitlines(keepends=True):
            match = re.fullmatch(r'\s*let (\w+)=([^;]*);', row.rstrip())
            key = match[1] if match and match[1] in self.bindings else None
            if aliases:
                row = name.sub(lambda m: aliases.get(m[0], m[0]), row)
            if key:
                rhs = row.split('=', 1)[1]
                if rhs in values:
                    aliases[key] = values[rhs]
                    continue
                values[rhs] = key
            rows.append((key, row))
        used, kept = set(), []
        for key, row in reversed(rows):
            if key and key not in used:
                continue
            used.update(name.findall(row))
            kept.append(row)
        return start + sep + ''.join(reversed(kept))

    def preamble(self, mod):
        imports = [
            mod, 'list', 'list_words', 'nat', 'logic', 'bool', 'bitvec',
            'owned_pin_solver', 'owned_pin_loop', 'body', 'owned', 'owned_pin',
            'owned_pin_access', 'owned_pin_buffer_calls', 'owned_pin_budget',
            'owned_pin_trace', 'owned_pin_model',
        ]
        return '\n'.join(f'import {name};' for name in imports) + f"""

fn {self.fn} → List<Func> {{ {self.entry}::program }}
theorem {self.total}:FoldTotal({self.fn}) {{ {self.entry}_pres_total() }}
fn {self.world} → Callees(read_tys()) {{ leaf_world(read_schema(),{self.fn}) }}
"""


def entry_pin(f, prefix):
    """The bundled API consumed by the linked public symbol generation."""
    name = f.name
    ty = name + "::PinInput"
    args_decl = ", ".join(x + (": List<u64>" if p != "T" else ": u64")
                          for p, x in zip(f.ps, f.vars))
    actual = ["a." + x for x in f.vars]
    call_src = call(name, actual)
    proof = call(f.fn, actual + ["a.fits"])
    if f.ptr is None or not f.mut or f.nr != 1:
        raise ValueError("entry must accept one mutable word buffer and return a word")
    return f"""
record {name}_PinInput {{ {args_decl}, fits: buf.len() < Nat::pow(2, 64) }}
def {ty}: Type = {name}_PinInput;
fn {name}::pin_args(a: {ty}) → PinData({name}::schema) {{ {args(f.ps,actual)} }}
fn {name}::pin_result(a: {ty}) → PinData({name}::schema) {{ mut_result({call_src}) }}
theorem {name}::pin(a: {ty}):
    leaf_world({name}::schema, owned::program_fns({name}::program), 0, {name}::pin_args(a)) = {name}::pin_result(a) {{
    {proof}.left
}}
"""


def order(routines):
    """Emit a callee first. Only loop back edges may recurse."""
    marked, active = {}, set()
    def visit(i):
        if i in marked:
            return
        if i in active:
            raise ValueError(f"recursive Call at {i}, expected Jump")
        active.add(i)
        for g in routines[i].calls:
            if g not in routines:
                raise ValueError(f"{routines[i].name}: missing callee in slot {g}")
            visit(g)
        active.remove(i)
        marked[i] = None
    visit(0)
    if marked.keys() != routines.keys():
        raise ValueError("unreachable routines: " + str(routines.keys() - marked.keys()))
    return list(marked)


def wrap_proof(source, width=124):
    """Break generated argument lists at commas. Heather fmt keeps these breaks."""
    for row in source.splitlines():
        if '"' in row or '//' in row:
            yield row
            continue
        indent = ' ' * (len(row) - len(row.lstrip()) + 4)
        while len(row) > width:
            end = row.rfind(' else ', width // 2, width)
            if end == -1:
                end = row.rfind(', ', 0, width)
                if end == -1:
                    end = max(row.rfind('(', 0, width), row.rfind('{ ', 0, width))
                    if end == -1:
                        break
                end += 1
            yield row[:end]
            row = indent + row[end:].lstrip()
        yield row


def generate(source_path, entry, prefix, routines=None, special=None, patch=None, *,
             extra_imports=(), before="", after="", builder_type=Builder):
    """Regenerate in a scratch file, promoting only a checked complete candidate."""
    root = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description=__doc__)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--check", action="store_true", help="reject stale proofs, leave the solver unchanged")
    output.add_argument("--out", type=Path, help="check and write to a separate path")
    parser.add_argument("--cache-dir", default=os.environ.get("HEATHER_CACHE_DIR", "target/native-images"))
    parser.add_argument("--binary", default="target/release/heather")
    opts = parser.parse_args()
    source_path = root / source_path
    original = source_path.read_text()
    command = "python3 " + str(Path(sys.argv[0]).resolve().relative_to(root))
    banner = "// Source agreement. Regenerate with " + command
    marker = "// Proof imports for " + entry
    start = original.split(banner)[0].rstrip() + "\n"
    if marker in start:
        left, sep, right = start.partition(marker)
        start = left + right.split("// End proof imports\n", 1)[1]
    if banner in original and not original.rstrip().endswith("// End source agreement"):
        raise ValueError("additional declarations after generated proof")
    if not opts.binary:
        raise ValueError("missing Heather executable")

    def run(mode, *params, capture=False):
        cmd = [opts.binary, mode, "--limits", "dev,cpu=1200"]
        if mode != "fmt":
            cmd.extend(["--cache-dir", str(opts.cache_dir), "--kernel-workers", "1"])
        return subprocess.run(cmd + list(params), cwd=root, check=True,
                              stdout=subprocess.PIPE if capture else None, text=True).stdout
    with tempfile.TemporaryDirectory(prefix="owned-pin-") as tmp:
        dest = Path(tmp) / ("pin_" + source_path.name)
        src = ("" if "import body;" in start else "import body;\n") + start
        if routines is None:
            ir, routines = discover(run, dest, src, entry)
        else:
            dest.write_text(src)
            ir = read(run("eval", "--type", "List<Func>", dest,
                          "owned::program_fns(" + entry + "::program)", capture=True))
        if set(routines) != set(range(len(ir))):
            raise ValueError(f"expected metadata for all {len(ir)} routines")
        if routines[0].name != entry:
            raise ValueError("slot zero must be the source entry")
        for i, routine in routines.items():
            routine.setup(i, ir[i], "pin_")
        emitter = builder_type(routines, entry, prefix)
        header = emitter.preamble(source_path.stem)
        raw_imports, defs = header.rsplit("\n\nfn ", 1)
        imports = [row for row in raw_imports.splitlines()
                   if row and row not in start and row != f"import {source_path.stem};"]
        chunks = [banner, before, "fn " + defs]
        for i in order(routines):
            code = emitter.derive(i, (special or {}).get(i, {}))
            chunks.append(emitter.compact(patch(i, code) if patch else code))
        chunks += [after, entry_pin(routines[0], prefix), "// End source agreement"]
        helpers = []
        if emitter.uses_join:
            helpers.append("owned_pin_join")
        if any(f.measured for f in routines.values()):
            helpers.append("tactic")
        if emitter.uses_flags:
            helpers.append("owned_pin_short")
        for mod in [*extra_imports, *helpers]:
            row = f"import {mod};"
            if row not in start and row not in imports:
                imports.append(row)
        bound = list(re.finditer(r"^import .+;\n", start, re.MULTILINE))[-1].end()
        section = "\n".join([marker] + imports + ["// End proof imports\n"])
        start = start[:bound] + section + start[bound:]
        dest.write_text(start + "\n" + "\n".join(chunks) + "\n")
        run("fmt", dest)
        pre, sep, proof = dest.read_text().partition(banner)
        dest.write_text(pre + sep + "\n".join(wrap_proof(proof)) + "\n")
        run("fmt", dest)
        run("check", "--review", "--deny-axioms", dest)
        checked = dest.read_text()
    if opts.check:
        if checked != original:
            raise SystemExit(f"stale source agreement, run {command}")
        return
    if original != source_path.read_text():
        raise SystemExit("source changed during proof generation")
    if opts.out or checked != original:
        (opts.out or source_path).write_text(checked)
