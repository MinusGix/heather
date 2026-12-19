#!/usr/bin/env python3
# Copyright 2026 The Heather Authors
# SPDX-License-Identifier: Apache-2.0
"""Print a Heather module from Lean's own reading of a Lean module.

    translate.py <dump.json> <lean source> [-o out.hthr] [--names names.json]

The input is what Dump.lean writes: the syntax tree of each command, the
constant and type Lean resolved each term to, and the signatures of the
constants named. Nothing here parses Lean or guesses what a name means.
How each Lean form is written in Heather is in lib/x86/README.md (§2 to §4),
and which method here holds each rule is in README.md beside this file. A
form with no rule is printed as a `TODO(lean-import)` comment holding the
Lean source, and counted in the report on stderr.
"""
import json
import os
import re
import sys

WIDTH = 120
HERE = os.path.dirname(os.path.abspath(__file__))
UPSTREAM = "3237c1496bb7566637d2bacf51c67d8c984d4e56"

# ---------------------------------------------------------------- layout

def T(s):
    return ('text', s)


def cat(*ds):
    out = []
    for d in ds:
        if d is None:
            continue
        if isinstance(d, str):
            d = T(d)
        if d[0] == 'cat':
            out.extend(d[1])
        else:
            out.append(d)
    return ('cat', out)


LINE = ('line', ' ')
SOFT = ('line', '')
HARD = ('hard',)


def group(d):
    return ('group', d)


def nest(d):
    return ('nest', cat(d))


def fill(items, sep=','):
    """Items after one another, as many to a line as fit; a line ends between
    items in preference to inside one."""
    parts = []
    for i, it in enumerate(items):
        parts.append(('fsep', sep, cat(it)) if i else group(it))
    return cat(*parts)


def blk(body, open_='{', close='}', sep=' '):
    """Braces around `body`: on one line where the enclosing group is, else
    the body on lines of its own, indented from the line the brace opens on."""
    return ('blk', open_, cat(body), close, sep)


def fits(rem, items, rest):
    """Whether `items`, laid flat, and what follows them up to the next place a
    line may end, take at most `rem` columns."""
    stack = list(items)
    ri = len(rest)
    while rem >= 0:
        if not stack:
            if ri == 0:
                return True
            ri -= 1
            stack.append(rest[ri])
            continue
        bind, ind, mode, d = stack.pop()
        t = d[0]
        if t == 'text':
            rem -= len(d[1])
        elif t == 'cat':
            for x in reversed(d[1]):
                stack.append((bind, ind, mode, x))
        elif t == 'nest':
            stack.append((bind, ind, mode, d[1]))
        elif t == 'line':
            if mode == 'flat':
                rem -= len(d[1])
            else:
                return True
        elif t in ('hard', 'nl'):
            return mode != 'flat'
        elif t == 'group':
            stack.append((bind, ind, mode, d[1]))
        elif t == 'fsep':
            rem -= len(d[1])
            if mode != 'flat':
                return rem >= 0
            rem -= 1
            stack.append((bind, ind, mode, d[2]))
        elif t == 'blk':
            if mode != 'flat':
                rem -= len(d[1])
                return rem >= 0
            stack.append((bind, ind, mode, T(d[4] + d[3])))
            stack.append((bind, ind, mode, d[2]))
            stack.append((bind, ind, mode, T(d[1] + d[4])))
    return False


def render(doc, width=WIDTH):
    """Lay `doc` out. A line that continues an expression is indented four
    columns from the block it is in, however deep the expression."""
    out = []
    col = 0
    line_ind = 0
    stack = [(0, 0, 'break', doc)]
    while stack:
        bind, ind, mode, d = stack.pop()
        t = d[0]
        if t == 'text':
            out.append(d[1])
            col += len(d[1])
        elif t == 'cat':
            for x in reversed(d[1]):
                stack.append((bind, ind, mode, x))
        elif t == 'nest':
            stack.append((bind, bind + 4, mode, d[1]))
        elif t == 'line' and mode == 'flat':
            out.append(d[1])
            col += len(d[1])
        elif t in ('line', 'hard'):
            out.append('\n' + ' ' * ind)
            col = line_ind = ind
        elif t == 'nl':
            out.append('\n' + ' ' * d[1])
            col = line_ind = d[1]
        elif t == 'group':
            flat = fits(width - col, [(bind, ind, 'flat', d[1])], stack)
            stack.append((bind, ind, 'flat' if flat else 'break', d[1]))
        elif t == 'fsep':
            out.append(d[1])
            col += len(d[1])
            if mode == 'flat' or fits(width - col - 1, [(bind, ind, 'flat', d[2])], stack):
                out.append(' ')
                col += 1
                stack.append((bind, ind, 'flat', d[2]))
            else:
                out.append('\n' + ' ' * ind)
                col = line_ind = ind
                stack.append((bind, ind, 'break', group(d[2])))
        elif t == 'blk':
            if mode == 'flat':
                stack.append((bind, ind, mode, T(d[4] + d[3])))
                stack.append((bind, ind, mode, d[2]))
                stack.append((bind, ind, mode, T(d[1] + d[4])))
            else:
                inner = line_ind + 4
                stack.append((bind, ind, mode, T(d[3])))
                stack.append((bind, ind, mode, ('nl', line_ind)))
                stack.append((inner, inner, 'break', d[2]))
                stack.append((bind, ind, mode, ('nl', inner)))
                stack.append((bind, ind, mode, T(d[1])))
    text = ''.join(out)
    return '\n'.join(line.rstrip() for line in text.split('\n'))


# ---------------------------------------------------------------- expressions

# a `_` pattern that a printed type may need named: resolved once the module is printed
HOLE_OPEN, HOLE_CLOSE = '\x01', '\x02'


def hygienic_holes(text, holes, used, alias):
    """Each value Lean named hygienically: its base name where it is used, and where it is
    matched if it is used, and `_` where it is matched and not used. A value an arm's `_`
    matches is the value matched, by its name (`alias`)."""
    def one(m):
        how, full = holes[int(m.group(1))]
        if how == 'ref' and full in alias:
            return alias[full]
        return local_name(full.split('._@.')[0]) if how == 'ref' or full in used else '_'
    return re.sub(HOLE_OPEN + '([^' + HOLE_CLOSE + ']*)' + HOLE_CLOSE, one, text)


P_LOW, P_OR, P_AND, P_CMP, P_BOR, P_XOR, P_BAND, P_SHIFT, P_ADD, P_MUL, P_POW, P_PREFIX, P_POST = (
    0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 18, 20)


class E:
    """A printed expression and how tightly it binds."""

    def __init__(self, doc, prec=P_POST, cmp=False):
        self.doc = cat(doc)
        self.prec = prec
        self.cmp = cmp        # a comparison: a proposition unless a Bool is expected
        self.ty = None        # the type Lean gave the term, where the dump has it


def par(e, need):
    if e.prec < need:
        return E(cat('(', e.doc, ')'), P_POST, e.cmp)
    return e


def as_bool(e):
    """A comparison where nothing says a Bool is expected: `(a == b: Bool)`."""
    if e.cmp:
        return E(cat('(', e.doc, ': Bool)'))
    return e


def call(head, args):
    if not args:
        return cat(head, '()')
    return cat(head, '(', nest(fill([a.doc if isinstance(a, E) else a for a in args])), ')')


def binop(op, l, r, prec, right_assoc=False, cmp=False):
    lp, rp = (prec + 1, prec) if right_assoc else (prec, prec + 1)
    return E(cat(par(l, lp).doc, ' ' + op, nest(cat(group(LINE), par(r, rp).doc))), prec, cmp)


# Heather's `++` is on the rung of `+` but associates to the right with it: `a ++ b + c` is
# `a ++ (b + c)` and `a + b ++ c` is `a + (b ++ c)`. An append is therefore printed a step
# looser than `+`: it takes a sum on its right bare, and anything as loose as a sum on its left
# in parentheses, and is itself parenthesized as an operand of `+`.
P_APPEND = P_ADD - 1


def append_op(l, r):
    return E(cat(par(l, P_ADD + 1).doc, ' ++', nest(cat(group(LINE), par(r, P_APPEND).doc))), P_APPEND)


# ---------------------------------------------------------------- names

GREEK = {'α': 'A', 'β': 'B', 'γ': 'C', 'δ': 'D', 'ε': 'E', 'ι': 'I', 'κ': 'K', 'μ': 'M', 'ν': 'N',
         'π': 'P', 'ρ': 'R', 'σ': 'S', 'τ': 'T', 'φ': 'F', 'ω': 'W'}


# Names that cannot be locals of the declaration being printed, and what they are instead. A
# local `j` that is applied, `j(b)`, is read as the J eliminator
# (docs/language/let-and-blocks-design.md §5.3), so in a declaration that applies one it is `jx`.
LOCAL_RENAMES = {}

# Words Heather's grammar keeps, which no binder may be named
# (docs/language/let-and-blocks-design.md §5.2), and the names locals so named take.
KEYWORD_LOCALS = {'split': 'splits', 'match': 'matched', 'fun': 'func', 'if': 'iff', 'Type': 'ty'}


def local_name(n):
    """A binder's name in Heather: Greek type variables as Latin capitals,
    primes as a numbered suffix, and a word the grammar keeps renamed."""
    if n in LOCAL_RENAMES:
        return LOCAL_RENAMES[n]
    if n in KEYWORD_LOCALS:
        return KEYWORD_LOCALS[n]
    return plain_name(n)


def plain_name(n):
    """A part of a global name: as a binder's, but a declaration may be named `split`."""
    if n in GREEK:
        return GREEK[n]
    primes = len(n) - len(n.rstrip("'"))
    if primes:
        n = n.rstrip("'") + '_' + str(primes)
    if n.endswith('?'):
        n = n[:-1] + '_opt'
    return n


def cap(s):
    return s[0].upper() + s[1:]


def snake(s):
    """`GuestSpace` -> `guest_space`, `X87` -> `x87`, `VmxExit` -> `vmx_exit`, and an opcode
    map's bytes kept whole: `Map0F3A` -> `map_0f3a`."""
    m = re.fullmatch(r'(.*[a-z])(0F[0-9A-F]*)', s)
    if m:
        return snake(m.group(1)) + '_' + m.group(2).lower()
    return re.sub(r'(?<=[a-z0-9])(?=[A-Z])', '_', s).lower()


_TYPE_PATHS = None


def type_paths():
    """The full Lean names of the model's types (`model_types.py` writes them)."""
    global _TYPE_PATHS
    if _TYPE_PATHS is None:
        try:
            with open(os.path.join(HERE, 'model-type-paths.json')) as f:
                _TYPE_PATHS = set(json.load(f))
        except FileNotFoundError:
            _TYPE_PATHS = set()
    return _TYPE_PATHS


# Namespaces of the source that are not written here. The instruction syntax and its meaning
# are under `X86.Insn`, a third of the model's names, and none of them is also a name of
# `X86` itself (model_types.py checks this), so the source could open it everywhere.
OPEN_NAMESPACES = ('X86.Insn',)


def root_len(parts):
    """How many leading parts of a Lean name are namespace that Heather does not write."""
    for ns in OPEN_NAMESPACES:
        k = ns.count('.') + 1
        if parts[:k] == ns.split('.') and len(parts) > k:
            return k
    return 1 if parts[0] == 'X86' else 0


def heather_path(names, cname):
    """A model constant's Heather path: `X86.Dr7.kind` -> `Dr7::kind`.

    A path in Heather has one owner, and the owner is a type. So the owner is the longest
    prefix of the Lean name that is a type of the model, and what follows it is one name:
    `X86.Vmcb.Save.start`, where `Vmcb` is a type and `Vmcb.Save` only a namespace, is
    `Vmcb::Save_start`, and `X86.VectorOf.debug`, where `VectorOf` is only a namespace, is
    `VectorOf_debug` (issues/path-owner-must-be-a-type.md)."""
    if cname in NAME_OVERRIDES:
        return NAME_OVERRIDES[cname]
    parts = cname.split('.')
    for k in range(len(parts), 1, -1):
        renamed = names.get('type:' + '.'.join(parts[:k]))
        if renamed:
            return '::'.join([renamed] + ['_'.join(plain_name(p) for p in parts[k:])] * (k < len(parts)))
    root = root_len(parts)
    types = type_paths()
    for k in range(len(parts) - 1, root, -1):
        if '.'.join(parts[:k]) in types or (k == root + 1 and parts[root] in CORE_TYPES):
            owner = heather_path(names, '.'.join(parts[:k])) if k > root + 1 else plain_name(parts[root])
            return owner + '::' + '_'.join(plain_name(p) for p in parts[k:])
    return '_'.join(plain_name(p) for p in parts[root:])


def module_path(lean_module):
    return '::'.join(snake(p) for p in lean_module.split('.'))


# Types and constructors of the standard modules the copy imports. A constructor of a model type
# with one of these names would hide it in its own module, so such a type's constructors carry
# the type's name, as they do when two types of a module share one.
CORE_NAMES = {'None', 'Some', 'Nil', 'Cons', 'True', 'False', 'Pair', 'Zero', 'Succ', 'Inl', 'Inr', 'And', 'Or',
              'Not', 'Iff', 'Exists', 'Ok', 'Err', 'OfNat', 'NegSucc', 'Break', 'Next', 'Return', 'IsTrue', 'Bool',
              'Nat', 'Int', 'List', 'Option', 'Result', 'BitVec', 'String', 'Type', 'Fin'}

# Lean core constructors and types under the names Heather's library has.
CORE_CTORS = {
    'Bool.true': 'True', 'Bool.false': 'False', 'Option.some': 'Some', 'Option.none': 'None',
    'List.nil': 'Nil', 'List.cons': 'Cons', 'Prod.mk': 'Pair', 'Nat.zero': 'Zero', 'Nat.succ': 'Succ',
    'Except.ok': 'Ok', 'Except.error': 'Err', 'Sum.inl': 'Inl', 'Sum.inr': 'Inr',
    'Unit.unit': 'trivial', 'PUnit.unit': 'trivial', 'Int.ofNat': 'OfNat', 'Int.negSucc': 'NegSucc',
}
# The module a core constructor's type is in, where it is not one every module imports.
# the constructors of core types, for a match that must know whether its arms cover them all
CORE_CTOR_LISTS = {'Nat': ['Nat.zero', 'Nat.succ'], 'Bool': ['Bool.false', 'Bool.true'],
                   'List': ['List.nil', 'List.cons'], 'Option': ['Option.none', 'Option.some'],
                   'Prod': ['Prod.mk']}
CORE_ARITY = {'Nat.zero': 0, 'Nat.succ': 1, 'Bool.false': 0, 'Bool.true': 0, 'List.nil': 0,
              'List.cons': 2, 'Option.none': 0, 'Option.some': 1, 'Prod.mk': 2}
CORE_CTOR_MODULES = {'Int.ofNat': 'int', 'Int.negSucc': 'int'}
CORE_TYPES = {
    'List': ('List', 'list'), 'Option': ('Option', 'option'), 'Prod': ('Pair', 'pair'), 'Nat': ('Nat', None),
    'Int': ('Int', 'int'), 'Bool': ('Bool', 'bool'), 'String': ('String', None), 'BitVec': ('BitVec', 'bitvec'),
    'Fin': ('Fin', None), 'Unit': ('True', None), 'Empty': ('False', 'logic'), 'PUnit': ('True', None), 'Sum': ('Or', 'logic'),
}
# Lean core functions: how the call is written, and the module that has it.
#   ('dot', m)   receiver.m(other arguments)      ('path', f)  f(arguments)
#   ('tmpl', s)  s with {0}, {1}, ... replaced    ('field', f) receiver.f
CORE = {
    'List.map': ('dot', 'map', 'list'), 'List.filter': ('dot', 'filter', 'list'),
    'List.range': ('path', 'List::range', 'list'), 'List.foldl': ('dot', 'foldl', 'list'),
    'List.foldr': ('dot', 'foldr', 'list'), 'List.length': ('dot', 'len', 'list'),
    'List.any': ('dot', 'any_bit', 'list'), 'List.all': ('dot', 'all_bit', 'list'),
    'List.contains': ('dot', 'contains', 'x86::base::prelude'),
    'List.zipIdx': ('dot', 'zipIdx', 'x86::base::prelude'),
    'List.getD': ('dot', 'getD', 'x86::base::prelude'),
    'List.flatMap': ('dot', 'flatMap', 'x86::base::prelude'), 'List.flatten': ('dot', 'flatten', 'x86::base::prelude'),
    'List.isEmpty': ('dot', 'isEmpty', 'x86::base::prelude'),
    'List.takeWhile': ('dot', 'takeWhile', 'x86::base::prelude'),
    'List.idxOf': ('dot', 'idxOf', 'x86::base::prelude'), 'List.lookup': ('dot', 'lookup', 'x86::base::prelude'),
    'List.filterMap': ('dot', 'filterMap', 'x86::base::prelude'),
    'List.findSome?': ('dot', 'findSome', 'x86::base::prelude'),
    'List.eraseIdx': ('dot', 'eraseIdx', 'x86::base::prelude'),
    'List.set': ('dot', 'set', 'x86::base::prelude'), 'Sum.getRight?': ('dot', 'getRight_opt', 'x86::base::prelude'),
    'Int.natAbs': ('dot', 'natAbs', 'int'),
    'Nat.sqrt': ('dot', 'sqrt', 'x86::base::prelude'),
    'List.reverse': ('dot', 'rev', 'list'), 'List.take': ('dot', 'take', 'list'), 'List.drop': ('dot', 'drop', 'list'),
    "List.range'": ('path', 'List::range_from', 'list'), 'List.find?': ('dot', 'find', 'list'),
    'List.head?': ('dot', 'head', 'list'), 'List.headD': ('dot', 'head_or', 'list'),
    'List.zip': ('dot', 'zip', 'list'),
    'Option.any': ('dot', 'any', 'x86::base::prelude'), 'Option.all': ('dot', 'all', 'x86::base::prelude'),
    'Option.filter': ('dot', 'filter', 'x86::base::prelude'), 'Option.or': ('dot', 'or', 'x86::base::prelude'),
    'Option.toList': ('dot', 'toList', 'x86::base::prelude'),
    'Bool.toNat': ('dot', 'toNat', 'x86::base::prelude'), 'Nat.log2': ('dot', 'log2', 'x86::base::prelude'),
    'Option.bind': ('dot', 'and_then', 'option'), 'Option.map': ('dot', 'map', 'option'),
    'Option.getD': ('dot', 'unwrap_or', 'option'), 'Option.isSome': ('dot', 'is_some', 'option'),
    'Option.isNone': ('dot', 'is_none', 'option'),
    'BitVec.toNat': ('dot', 'toNat', 'bitvec'), 'BitVec.toInt': ('dot', 'toInt', 'bitvec'),
    'Prod.fst': ('field', 'fst', 'pair'), 'Prod.snd': ('field', 'snd', 'pair'),
    'Decidable.decide': ('tmpl', '{0}', None), 'not': ('tmpl', '!{0}', 'bool'), 'Bool.not': ('tmpl', '!{0}', 'bool'),
    'id': ('tmpl', '{0}', None), 'Pure.pure': ('path', 'Pointed::ret', None),
}
# Functions of `Bits` that the copy calls by path though a word is among their arguments.
BITS_PATH = {'X86.Bits.slice', 'X86.Bits.udiv'}
# `Bits` functions that are the standard library's.
BITS_STD = {'X86.Bits.toNat': 'toNat', 'X86.Bits.toInt': 'toInt'}
# Names the hand-written base gave where the rule below would give another.
# `Steps` and `Trace` are inductive families there, functions here (lib/x86/README.md, D5).
NAME_OVERRIDES = {'X86.Lts.Reachable': 'Reachable', 'X86.Lts.Steps': 'Lts::Steps', 'X86.Lts.Trace': 'Lts::Trace'}
HAND_FUNCTIONS = {'X86.Lts.Steps', 'X86.Lts.Trace'}


# ---------------------------------------------------------------- syntax tree

def kind(n):
    if n is None or 'k' not in n:
        return None
    return n['k'].replace('Lean.Parser.', '')


def kids(n):
    return n['a'] if n is not None and 'k' in n else []


def is_null(n):
    return kind(n) == 'null'


def span(n):
    if n is None:
        return None
    if 'k' in n:
        if '_sp' not in n:
            lo = hi = None
            for c in n['a']:
                s = span(c)
                if s:
                    lo = s[0] if lo is None else min(lo, s[0])
                    hi = s[1] if hi is None else max(hi, s[1])
            n['_sp'] = (lo, hi) if lo is not None else None
        return n['_sp']
    if 'p' in n:
        return (n['p'], n['e'])
    return None


def atoms(n):
    if n is None:
        return
    if 'k' in n:
        for c in n['a']:
            yield from atoms(c)
    else:
        yield n


class Unsupported(Exception):
    pass


class Module:
    def __init__(self, dump, source, names):
        d = json.load(open(dump))
        self.lean_module = d['module']
        # `open X in cmd` opens X for Lean's reading of cmd only; the dump has already resolved
        # every name in it, so the command is printed as if written alone
        self.commands = [kids(c)[2] if kind(c) == 'Command.in' else c for c in d['commands']]
        self.consts = {c['name']: c for c in d['consts']}
        try:
            with open(os.path.join(HERE, 'model-types.json')) as f:
                self.model_types = json.load(f)
        except OSError:
            self.model_types = {}
        self.infos = {}
        self.lift_at = {}             # where each `(← e)` stood, by the name Lean bound its value to
        for i in d['infos']:
            if 'lift' in i:
                if not i['binder']:
                    at = self.lift_at.get(i['lift'])
                    if at is None or i['e'] - i['p'] < at[1] - at[0]:
                        self.lift_at[i['lift']] = (i['p'], i['e'])
                continue
            self.infos.setdefault((i['p'], i['e']), []).append(i)
        self.lift_names = {}          # that name -> the name the action is bound to here
        self.src = open(source, 'rb').read()
        self.names = names            # Lean constructor -> Heather name, every module so far
        self.imports = set()
        self.todos = []
        self.hygienic_used = set()
        self.holes = []
        self.decl_holes = 0
        self.hygienic_alias = {}
        self.workarounds = set()
        self.variables = []           # binders of `variable` commands in scope
        self.scopes = []              # how many there were when each open section began
        self._sharers = None          # constructor names and the types in scope that have one
        self.source = source
        self.declaring = None         # the constant the command at hand declares
        self.recursive = False        # whether it names itself
        self.rec_arg = None           # the parameter its structural recursion descends on
        self.rec_name = None
        self.bound = set()
        self.fresh = 0
        self.locals_in_decl = set()
        self.carriers = []            # for each `do` block that is a term: its type's head, if an alias
        self.inline_binds = 0         # how many `(<- e)` were printed where they stand
        self.actions = set()          # spans of the computations a `<-` binds with no type written
        self.assign_ctor_names()

    # ------------------------------------------------------------ helpers

    def text(self, n):
        s = span(n)
        return self.src[s[0]:s[1]].decode() if s else ''

    def todo(self, what, n=None):
        self.todos.append(what)
        src = ' '.join(self.text(n).split()) if n is not None else ''
        raise Unsupported(f'{what}: {src}' if src else what)

    def need(self, module):
        if module:
            self.imports.add(module)

    def info(self, n, sk=None):
        s = span(n)
        if s is None:
            return None
        cands = self.infos.get(s, [])
        if sk:
            for i in cands:
                if i['sk'].endswith(sk):
                    return i
        k = kind(n)
        for i in cands:
            if k and i['sk'].replace('Lean.Parser.', '') == k:
                return i
        return cands[0] if cands else None

    def const(self, name):
        return self.consts.get(name)

    def is_type_const(self, c):
        return c is not None and (c['kind'] == 'induct' or (c['kind'] == 'defn' and c['retHead'] == '$sort'))

    def is_alias(self, c):
        return c is not None and c['kind'] == 'defn' and c['retHead'] == '$sort'

    # ------------------------------------------------------------ names

    def assign_ctor_names(self):
        """Constructors of this module's types: the source's name with a
        capital, or `Type_Ctor` for every constructor of a type one of whose
        names an earlier constructor of the module, a type of the model, or a
        standard type has. Heather has one space of names for types and
        constructors, and a module that gets one name from two imports passes
        neither on; so a constructor spelled as a type would take the type's
        name away from every module downstream of both."""
        seen = set(CORE_NAMES) | set(self.model_types)
        self.clashing = {}
        declared = []
        every = set()
        for cmd in self.commands:
            if kind(cmd) == 'Command.declaration' and any(kind(x) == 'Command.declId' for x in kids(kids(cmd)[1])):
                every.add(self.declared_name(kids(cmd)[1]))
        for cmd in self.commands:
            if kind(cmd) != 'Command.declaration':
                continue
            body = kids(cmd)[1]
            if not any(kind(x) == 'Command.declId' for x in kids(body)):
                continue
            tname = self.declared_name(body)
            c = self.const(tname)
            declared.append(tname)
            if c and self.is_type_const(c):
                # a constructor may not have the name of a type of its module
                seen.add(tname.rsplit('.', 1)[-1])
                owner = tname.rsplit('.', 1)[0]
                oc = self.const(owner)
                root = root_len(tname.split('.'))
                under_type = len(tname.split('.')) > root + 1
                owner_first = oc is not None and (oc['mod'] != '' or owner in declared)
                # a member is attached to one type, so a type with members of its own
                # (`Sem.Breakpoint.covers`) is not under another
                members = any(d.startswith(tname + '.') for d in every)
                if under_type and (kind(body) == 'Command.inductive' or not owner_first or members) \
                        and tname not in NAME_OVERRIDES:
                    # Heather declares no inductive under an owner's name, and a record only
                    # under an owner declared before it
                    self.names['type:' + tname] = '_'.join(tname.split('.')[root:])
                    self.renamed_types = getattr(self, 'renamed_types', set()) | {tname}
                    if members and kind(body) != 'Command.inductive' and owner_first:
                        self.member_types = getattr(self, 'member_types', set()) | {tname}
        for cmd in self.commands:
            if kind(cmd) != 'Command.declaration':
                continue
            body = kids(cmd)[1]
            if kind(body) != 'Command.inductive':
                continue
            tname = self.declared_name(body)
            c = self.const(tname)
            if not c:
                continue
            short = [cap(x.rsplit('.', 1)[1]) for x in c['ctors']]
            clash = any(s in seen for s in short)
            tshort = tname.rsplit('.', 1)[1]
            self.names['module:' + tname] = self.lean_module
            for full, s in zip(c['ctors'], short):
                self.names[full] = f'{tshort}_{s}' if clash else s
            if clash:
                # which rule of Heather's the names would break: a type and a constructor of
                # one name, or two constructors of one name in a module
                typed = any(s in self.model_types or s in CORE_NAMES for s in short)
                self.clashing[tname] = ('type-and-constructor-of-one-name' if typed
                                        else 'constructor-names-shared-within-module')
            seen.update(short)

    def lean_closure(self):
        """The model's modules this one imports, directly or through another."""
        root = self.source[:-len('/'.join(self.lean_module.split('.')) + '.lean')]
        seen, todo = set(), list(self.lean_imports())
        while todo:
            m = todo.pop()
            if m in seen or not m.startswith('X86.'):
                continue
            seen.add(m)
            try:
                src = open(os.path.join(root, *m.split('.')) + '.lean', 'rb').read()
            except OSError:
                continue
            todo += [x.group(1).decode()
                     for x in re.finditer(rb'^(?:public )?(?:meta )?import (?:all )?([\w.]+)', src, re.M)]
        return seen

    def sharers(self):
        """For each constructor name, the types in scope here that have a constructor of it:
        this module's and those of the modules it imports."""
        if self._sharers is None:
            scope = self.lean_closure() | {self.lean_module}
            out = {}
            for full, name in self.names.items():
                if full.split(':', 1)[0] in ('type', 'large', 'module'):
                    continue
                owner = full.rsplit('.', 1)[0]
                where = self.names.get('module:' + owner)
                if where is None or where in scope:
                    out.setdefault(name, set()).add(owner)
            self._sharers = out
        return self._sharers

    def declared_name(self, body):
        """The full name of the constant a declaration command declares."""
        decl_id = next(c for c in kids(body) if kind(c) == 'Command.declId')
        ident = kids(decl_id)[0]
        for i in self.infos.get(span(ident), []):
            if not i['head'].startswith('$'):
                return i['head']
        raw = ident['i']
        for cand in self.consts:
            if cand.endswith('.' + raw) or cand == raw:
                if self.consts[cand]['mod'] == '':
                    return cand
        return raw

    def hpath(self, cname):
        return heather_path(self.names, cname)

    def ctor_name(self, cname):
        if cname in CORE_CTORS:
            self.need(CORE_CTOR_MODULES.get(cname))
            return CORE_CTORS[cname]
        if cname in self.names:
            name = self.names[cname]
            if len(self.sharers().get(name, ())) > 1:
                # two types in scope have a constructor of this name: say which is meant
                self.workarounds.add('same-name-resolved-differently-under-cache')
                return self.type_name(cname.rsplit('.', 1)[0]) + '::' + name
            return name
        c = self.const(cname)
        if c and c['kind'] == 'ctor' and cname.endswith('.mk'):
            return self.type_name(c['induct'])
        self.todo(f'constructor {cname} has no Heather name yet (translate its module first)')

    def type_name(self, cname):
        if cname in CORE_TYPES:
            name, module = CORE_TYPES[cname]
            self.need(module)
            return name
        if cname.startswith('X86.'):
            return self.hpath(cname)
        self.todo(f'type {cname} has no Heather counterpart recorded')

    ARITH = {'HAdd.hAdd': ('+', P_ADD), 'HSub.hSub': ('-', P_ADD), 'HMul.hMul': ('*', P_MUL),
             'HDiv.hDiv': ('/', P_MUL), 'HMod.hMod': ('%', P_MUL), 'HPow.hPow': ('^', P_POW)}

    def ty_expr(self, x):
        """A type (or a term inside one) that the source does not write, from Lean's own."""
        if x is None:
            self.todo('a type the dump does not have')
        if 'pp' in x:
            self.todo(f'a type the dump gives only as text ({x["pp"]})')
        if 'sort' in x:
            return E('Type')
        if 'nat' in x:
            of = x.get('of')
            if of is not None and of.get('c') in ('BitVec', 'X86.Bits'):
                self.need('x86::base::bits')
                return E(call('Bits::ofNat', [self.ty_expr(of['a'][0]).doc, T(str(x['nat']))]))
            return E(str(x['nat']))
        if 'pi' in x:
            ret = self.ty_expr(x['ret'])
            d = ret.doc
            for b in reversed(x['pi']):
                ty = self.ty_expr(b['ty'])
                if b['bi'] != 'explicit':
                    d = cat('{' + local_name(b['n']) + ': ', ty.doc, '} → ', d)
                elif b['dep']:
                    d = cat('(' + local_name(b['n']) + ': ', ty.doc, ') → ', d)
                else:
                    d = cat(par(ty, P_OR).doc, ' → ', d)
            return E(d, P_LOW)
        args = [a for a in x.get('a', [])]
        if 'v' in x:
            name = local_name(x['v'])
            if x['v'] in self.lift_names:
                name = self.lift_names[x['v']]
            elif '._@.' in x['v']:
                # a value the source leaves unnamed (`_`) that this needs: it is named after
                # Lean's own name for it, here and where it is matched (`hygienic_holes`)
                self.hygienic_used.add(x['v'])
                self.holes.append(('ref', x['v']))
                name = HOLE_OPEN + str(len(self.holes) - 1) + HOLE_CLOSE
            if not args:
                return E(name)
            return E(call(name, [self.ty_expr(a).doc for a in args]))
        cname = x['c']
        if cname in self.ARITH and len(args) >= 2:
            sym, prec = self.ARITH[cname]
            return binop(sym, self.ty_expr(args[-2]), self.ty_expr(args[-1]), prec, right_assoc=(sym == '^'))
        if cname == 'BEq.beq' and len(args) == 4:
            e = binop('==', self.ty_expr(args[2]), self.ty_expr(args[3]), P_CMP)
            e.cmp = True
            return e
        if cname == 'ite' and len(args) == 5:
            # `if b then x else y` on a Bool `b`, which Lean decides as `b = true`
            cond = args[1]
            if cond.get('c') != 'Eq' or len(cond.get('a', [])) != 3 or cond['a'][2].get('c') != 'Bool.true':
                self.todo('an `if` on a proposition in a type')
            return E(group(cat('if ', self.ty_expr(cond['a'][1]).doc, ' ', blk(self.ty_expr(args[3]).doc), ' else ',
                               blk(self.ty_expr(args[4]).doc))), P_LOW)
        c = self.const(cname)
        if c is None:
            self.todo(f'constant {cname} is not in the dump')
        binders = c['binders']
        shown = [self.ty_expr(a) for a, b in zip(args, binders) if b['bi'] == 'explicit']
        shown += [self.ty_expr(a) for a in args[len(binders):]]
        if c['kind'] == 'ctor' and cname not in CORE_CTORS:
            # a constructor's parameters are the type's, which Heather does not write
            shown = shown[sum(1 for b in binders[:c['nparams']] if b['bi'] == 'explicit'):]
            if self.unwritten_fields(cname):
                return self.emit_call(cname, None, [self.ty_expr(a) for a in args[c['nparams']:]], [], whole=True)
        ri = self.recv_index(cname, c) if c['kind'] == 'defn' and cname.startswith('X86.') else None
        if ri is not None and ri < len(shown):
            # a function of its first argument's type, called as the source would write it
            return self.emit_call(cname, shown[ri], shown[:ri] + shown[ri + 1:], [], dotted=True)
        return self.emit_call(cname, None, shown, [])

    def fresh_name(self):
        for cand in ['v', 'w', 'u', 'z', 'y', 'x'] + [f'v{i}' for i in range(1, 99)]:
            if cand not in self.locals_in_decl:
                self.locals_in_decl.add(cand)
                return cand

    # ------------------------------------------------------------ identifiers

    def ident_chain(self, n):
        """An identifier token as a base (local or constant) and field steps."""
        raw = n['raw']
        comps = raw.split('.')
        offs = []
        pos = n['p']
        for c in comps:
            b = len(c.encode())
            offs.append((pos, pos + b))
            pos += b + 1
        for k in range(1, len(comps) + 1):
            cands = [i for i in self.infos.get((n['p'], offs[k - 1][1]), []) if i['sk'].endswith('ident')]
            if not cands:
                continue
            # a whole-token info of a projection chain is not the base
            if k > 1 and any(self.infos.get(offs[j]) for j in range(1, k)):
                continue
            base = cands[0]
            fields = []
            for j in range(k, len(comps)):
                fi = [i for i in self.infos.get(offs[j], [])]
                fields.append((comps[j], self.own_field(comps[j], fi[0]['head'] if fi else None)))
            if base['head'] == '$fvar':
                name = '.'.join(comps[:k])
                if k == 1 and n.get('_rename'):
                    name = n['_rename']
                d = self.declaring
                if d and name not in self.bound and (d == name or d.endswith('.' + name)):
                    # the declaration being made, named inside itself
                    return ('const', d, base), fields
                return ('local', name, base), fields
            return ('const', base['head'], base), fields
        return ('unknown', raw, None), []

    def own_field(self, name, head):
        """`x.f` inside the definition of `T.f`: Lean has the function being defined as a local
        there."""
        d = self.declaring
        if head == '$fvar' and d and d.endswith('.' + name):
            return d
        return head

    def base_expr(self, base):
        tag, name, info = base
        if tag == 'local':
            e = E(local_name(name))
            e.rty = ((info or {}).get('tyX') or {}).get('c')
            return e
        if tag == 'const' and name in ('Min.min', 'Max.max'):
            # a class function in Lean; here the function of the type it is used at
            if info is None or info['ty'] != 'Nat → Nat → Nat':
                self.todo(f'{name} as a function at a type other than Nat')
            self.need('nat')
            return E('Nat::' + name.split('.')[1])
        if tag == 'const':
            ex = (info or {}).get('exX')
            if ex is None and info is not None and (info['p'], info['e']) in self.actions:
                ex = self.found_from_type(name, info)
            return self.emit_call(name, None, [], [], ex=ex)
        self.todo(f'unresolved identifier {name}')

    def found_from_type(self, cname, info, lifts=None):
        """The implicit arguments of a call, as Lean found them, from the type the call has
        where it stands: what a `<-` binds is elaborated with nothing expected of it, so what
        only that type fixes has to be written
        (issues/bound-call-type-argument-fixed-by-later-use.md). A value Lean bound from a
        nested action `(← e)` is found only once that action is bound to a name here;
        `lifts`, if given, collects the ones met."""
        c = self.const(cname)
        tx, rx = (info or {}).get('tyX'), (c or {}).get('retX')
        if c is None or tx is None or rx is None or not c['binders'] \
                or any(b['bi'] not in ('implicit', 'explicit') for b in c['binders']):
            return None
        a = [self.type_at(rx, tx, b['n']) if b['bi'] == 'implicit' else None for b in c['binders']]
        if not any(x is not None for x in a):
            return None
        met = set()

        def walk(x):
            if isinstance(x, dict):
                if '__do_lift' in x.get('v', ''):
                    met.add(x['v'])
                for y in x.values():
                    walk(y)
            elif isinstance(x, list):
                for y in x:
                    walk(y)
        walk(a)
        if lifts is not None:
            lifts |= met
        if met - set(self.lift_names):
            return None
        # a value the printer cannot spell is left for Heather to find; the trial leaves no
        # trace (a name it reads is not thereby used)
        saved = (len(self.todos), set(self.imports), len(self.holes), set(self.hygienic_used),
                 dict(self.hygienic_alias), set(self.workarounds), set(self.locals_in_decl), self.fresh)
        for j, x in enumerate(a):
            if x is not None:
                try:
                    self.ty_expr(x)
                except Unsupported:
                    a[j] = None
        (todos, self.imports, holes, self.hygienic_used, self.hygienic_alias, self.workarounds,
         self.locals_in_decl, self.fresh) = saved
        del self.todos[todos:]
        del self.holes[holes:]
        if not any(x is not None for x in a):
            return None
        return {'c': cname, 'a': a, 'action': True}

    def field_step(self, recv, name, cname, args=None, named=None):
        """`recv.name args`, with `name` resolved to `cname`."""
        if cname is None or cname.startswith('$'):
            self.todo(f'unresolved field .{name}')
        e = self.emit_call(cname, recv, args or [], named or [], dotted=True)
        ret = (self.const(cname) or {}).get('retHead')
        e.rty = ret if ret and ret.startswith('X86.') else None
        return e

    def parent_path(self, child, ancestor):
        """The structures `child` extends on the way to `ancestor`, if it extends it."""
        if child == ancestor:
            return []
        for q in (self.const(child) or {}).get('parents', []):
            rest = self.parent_path(q['struct'], ancestor)
            if rest is not None:
                return [q['struct']] + rest
        return None

    # ------------------------------------------------------------ calls

    def explicit(self, c):
        return [b for b in c['binders'] if b['bi'] == 'explicit']

    def required(self, c):
        """Explicit parameters without a default value."""
        return [b for b in self.explicit(c) if b['tyHead'] not in ('optParam', 'autoParam')]

    def recv_index(self, cname, c):
        owner = cname.rsplit('.', 1)[0]
        heads = {owner}
        if owner == 'X86.Bits':
            heads.add('BitVec')
        for i, b in enumerate(self.explicit(c)):
            if b['tyHead'] in heads:
                return i
        return None

    def ordered_args(self, cname, c, recv, args):
        if recv is None:
            return list(args), None
        ri = self.recv_index(cname, c)
        if ri is None:
            # Lean falls back to the first explicit argument
            ri = 0
        return args[:ri] + [recv] + args[ri:], ri

    def unwritten_fields(self, cname):
        """Which of a constructor's fields, by position, the source leaves for Lean to work out."""
        c = self.const(cname)
        if c is None or c['kind'] != 'ctor' or cname in CORE_CTORS:
            return []
        return [j for j, b in enumerate(c['binders'][c['nparams']:]) if b['bi'] != 'explicit']

    def row_pat(self, p, rhs):
        """A row's pattern, knowing the unnamed values its result uses (`ctor_pat`)."""
        self.row_hyg = getattr(rhs, 'hyg', None)
        try:
            return self.pat(p)
        finally:
            self.row_hyg = None

    def hole_pat(self, var):
        """A `_` pattern Lean names `var`: named after it if what it matches is used."""
        self.holes.append(('pat', var))
        return cat(HOLE_OPEN + str(len(self.holes) - 1) + HOLE_CLOSE)

    def ctor_pat(self, cname, pats, ex=None):
        """A constructor pattern, with `_` for each field the source leaves unwritten. Where
        Lean's reading of the pattern (`ex`) binds such a field to a name, the field is given
        that name: `| sz, .low g` at `Reg sz` is `Low(sz, g)`, so that the index the arm's types
        mention is the field, as Heather's match refines it, and not the argument outside."""
        unwritten = self.unwritten_fields(cname)
        c = self.const(cname)
        given = ex.get('a', []) if ex and ex.get('c') == cname else []
        given = given[c['nparams']:] if c else []

        fields = c['binders'][c['nparams']:] if c else []

        def hole(j, q):
            # `_` unless what the arm prints needs the value Lean named (`hygienic_holes`)
            if render(q, 10 ** 6) != '_':
                return q
            if j < len(given) and 'v' in given[j] and not given[j].get('a') and '._@.' in given[j]['v']:
                return self.hole_pat(given[j]['v'])
            if not given and j < len(fields) and getattr(self, 'row_hyg', None):
                # Lean names the value of a field written `_` after the field (`size✝`)
                bound = {v for how, v in self.holes[self.decl_holes:] if how == 'pat'}
                named = {v for v in self.row_hyg if v.split('._@.')[0] == fields[j]['n'] and v not in bound}
                if len(named) == 1:
                    return self.hole_pat(next(iter(named)))
            return q
        if not unwritten and (len(given) == len(pats) or not given):
            pats = [hole(j, q) for j, q in enumerate(pats)]
        if unwritten:
            it = iter(pats)
            pats = []
            for j in range(len(c['binders']) - c['nparams']):
                if j not in unwritten:
                    pats.append(hole(j, next(it, cat('_'))))
                elif j < len(given) and 'v' in given[j] and not given[j].get('a') \
                        and '._@.' not in given[j]['v']:
                    # a name the source can use; a macro's hygienic one it cannot
                    name = local_name(given[j]['v'])
                    self.locals_in_decl.add(name)
                    pats.append(cat(name))
                else:
                    pats.append(cat('_'))
        name = self.ctor_name(cname)
        return call(name, pats) if pats else cat(name)

    def emit_call(self, cname, recv, args, named, dotted=False, ex=None, whole=False):
        c = self.const(cname)
        if c is None:
            self.todo(f'constant {cname} is not in the dump')
        named_docs = [cat(local_name(k) + ' := ', v.doc) for k, v in named]
        if dotted and recv is not None and getattr(recv, 'rty', None) and not c.get('proj'):
            # a function of a structure this one extends: Lean finds it through the part,
            # and Heather is given the part (`t.SystemSegment().present()`)
            for parent in self.parent_path(recv.rty, cname.rsplit('.', 1)[0]) or []:
                recv = E(cat(par(recv, P_POST).doc, '.' + self.type_name(parent) + '()'), P_POST)
        if c['kind'] == 'ctor':
            allargs = ([recv] if recv is not None else []) + list(args)
            unwritten = self.unwritten_fields(cname)
            if unwritten and not whole:
                # Lean works these out; here they are fields like the others
                own = c['binders'][c['nparams']:]
                given = (ex or {}).get('a', [])[c['nparams']:] if (ex or {}).get('c') == cname else []
                if len(given) < len(own) or len(allargs) != len(own) - len(unwritten):
                    self.todo(f'constructor {cname}, which has implicit fields, not applied to all of them')
                written = iter(allargs)
                allargs = [self.ty_expr(given[j]) if j in unwritten else next(written) for j in range(len(own))]
                self.workarounds.add('implicit-constructor-fields')
            fields = self.explicit(c) if not unwritten else c['binders'][c['nparams']:]
            allargs = [a if i < len(fields) and fields[i]['tyHead'] == 'Bool' else as_bool(a)
                       for i, a in enumerate(allargs)]
            name = self.ctor_name(cname)
            if not allargs and not named_docs:
                return E(name)
            return E(call(name, [a.doc for a in allargs] + named_docs))
        if c.get('proj') and cname not in CORE:
            if recv is None:
                if not args:
                    self.todo(f'projection {cname} used as a function')
                recv, args = args[0], args[1:]
            fname = cname.rsplit('.', 1)[1]
            if cname in ('Prod.fst', 'Prod.snd'):
                self.need('pair')
            owner = self.const(cname.rsplit('.', 1)[0])
            parents = {q['proj']: q['struct'] for q in (owner or {}).get('parents', [])}
            if cname in parents and not args and not named_docs:
                # the part of a structure that is a structure it extends
                return E(cat(par(recv, P_POST).doc, '.' + self.type_name(parents[cname]) + '()'), P_POST)
            e = E(cat(par(recv, P_POST).doc, '.' + local_name(fname)), P_POST)
            if args or named_docs:
                e = E(call(e.doc, [a.doc for a in args] + named_docs))
            return e
        if self.is_type_const(c):
            if recv is not None and c['kind'] == 'induct' and c['nindices']:
                # `m.Serve p i e`: the receiver goes where the relation takes it
                return self.type_app(cname, c, self.ordered_args(cname, c, recv, args)[0])
            return self.type_app(cname, c, ([recv] if recv is not None else []) + list(args))
        expl = self.explicit(c)
        placed = []
        if named and all(k in {b['n'] for b in expl} for k, _ in named):
            # `f (y := b) a`: each argument given by name goes to its own place, and the rest
            # fill the places left, in order
            ordered, placed = self.place_named(cname, c, recv, args, named)
            named_docs = []
        else:
            ordered, ri = self.ordered_args(cname, c, recv, args)
        ordered = [a if i < len(expl) and expl[i]['tyHead'] == 'Bool' else as_bool(a) for i, a in enumerate(ordered)]
        docs = [a.doc for a in ordered]
        if cname in BITS_STD:
            spec = ('dot', BITS_STD[cname], 'bitvec')
        else:
            spec = CORE.get(cname)
        if spec is None and not cname.startswith('X86.'):
            self.todo(f'Lean core function {cname} has no Heather counterpart recorded')
        missing = len(self.required(c)) - len(ordered)
        if len(ordered) > len(self.required(c)) and len(expl) > len(self.required(c)) and spec is not None:
            self.todo(f'{cname} with an optional argument given')
        extra = []
        if len(ordered) > len(expl):
            ordered, extra = ordered[:len(expl)], ordered[len(expl):]
            docs = [a.doc for a in ordered]
        etas = []
        if missing > 0 and (ordered or named_docs or dotted):
            etas = [self.fresh_name() for _ in range(missing)]
            ordered = ordered + [E(v) for v in etas]
            docs = [a.doc for a in ordered]
        if spec is not None:
            e = self.core_call(spec, cname, c, ordered, named_docs)
        else:
            e = self.model_call(cname, c, ordered, named_docs, recv is not None, missing > 0 and not etas, ex)
        if extra and getattr(e, 'head_docs', None):
            # the result is a function (its type an alias of one): `f(a, b)`, not `f(a)(b)`
            head, docs = e.head_docs
            e = E(call(head, docs + [a.doc for a in extra]))
        elif extra:
            e = E(call(par(e, P_POST).doc, [a.doc for a in extra]))
        if placed or etas:
            e = E(cat('λ ' + ' '.join(placed + etas) + ' => ', e.doc), P_LOW)
        return e

    def place_named(self, cname, c, recv, args, named):
        """The arguments of a call in parameter order, where some are given by name, and the
        names of the parameters still not given."""
        byname = dict(named)
        ri = None
        if recv is not None:
            ri = self.recv_index(cname, c)
            ri = 0 if ri is None else ri
        rest = list(args)
        out, missing = [], []
        for j, b in enumerate(self.explicit(c)):
            if b['n'] in byname:
                out.append(byname[b['n']])
            elif j == ri:
                out.append(recv)
            elif rest:
                out.append(rest.pop(0))
            elif b['tyHead'] in ('optParam', 'autoParam'):
                break
            else:
                v = self.fresh_name()
                missing.append(v)
                out.append(E(v))
        return out + rest, missing

    def core_call(self, spec, cname, c, ordered, named_docs):
        form, what, module = spec
        self.need(module)
        if form == 'tmpl':
            wanted = len(set(re.findall(r'\{(\d+)\}', what)))
            if len(ordered) < wanted:
                # written without all its arguments (`xs.map not`): take the rest as a function's
                missing = [self.fresh_name() for _ in range(wanted - len(ordered))]
                body = what.format(*[render(par(a, P_PREFIX).doc, 10 ** 6) for a in ordered] + missing)
                return E('λ ' + ' '.join(missing) + ' => ' + body, P_LOW)
            return E(what.format(*[render(par(a, P_PREFIX).doc, 10 ** 6) for a in ordered]),
                     P_PREFIX if what != '{0}' else (ordered[0].prec if ordered else P_POST))
        if form == 'path':
            if cname == 'Pure.pure':
                named_docs = named_docs + self.carrier_arg()
            return E(call(what, [a.doc for a in ordered] + named_docs))
        ri = self.recv_index(cname, c)
        if ri is None:
            ri = 0
        missing = []
        if ri >= len(ordered):
            # written without its receiver (`xs.filter Option.isSome`): take the arguments not
            # given as a function's
            arity = sum(1 for b in (c or {}).get('binders', []) if b['bi'] == 'explicit')
            if arity <= ri:
                self.todo(f'{cname} without its receiver')
            missing = [self.fresh_name() for _ in range(arity - len(ordered))]
            ordered = ordered + [E(v) for v in missing]
        recv = ordered[ri]
        rest = ordered[:ri] + ordered[ri + 1:]
        if form == 'field':
            e = E(cat(par(recv, P_POST).doc, '.' + what))
        else:
            e = E(call(cat(par(recv, P_POST).doc, '.' + what), [a.doc for a in rest] + named_docs))
        if missing:
            return E(cat('λ ' + ' '.join(missing) + ' => ', e.doc), P_LOW)
        return e

    def unfixed_generics(self, c):
        """The positions of a function's type parameters that none of its explicit parameters'
        types names: only the type expected of a call fixes them."""
        def names(x, v):
            if isinstance(x, dict):
                return x.get('v') == v or any(names(y, v) for y in x.values())
            if isinstance(x, list):
                return any(names(y, v) for y in x)
            return False
        bs = c['binders']
        return [j for j, b in enumerate(bs) if b['bi'] == 'implicit' and b['tyHead'] == '$sort'
                and not any(names(o.get('tyX'), b['n']) for o in bs if o['bi'] == 'explicit')]

    @staticmethod
    def mentions(x, v):
        """Whether the type `x` names the variable `v`."""
        if isinstance(x, dict):
            return x.get('v') == v or any(Module.mentions(y, v) for y in x.values())
        if isinstance(x, list):
            return any(Module.mentions(y, v) for y in x)
        return False

    def unfixed_values(self, c):
        """The positions of a function's implicit value parameters (`{sz: Size}`) that none of
        its explicit parameters' types names: only the type expected of a call fixes them."""
        def names(x, v):
            if isinstance(x, dict):
                return x.get('v') == v or any(names(y, v) for y in x.values())
            if isinstance(x, list):
                return any(names(y, v) for y in x)
            return False
        bs = c['binders']
        return [j for j, b in enumerate(bs) if b['bi'] == 'implicit' and b['tyHead'] != '$sort'
                and not any(names(o.get('tyX'), b['n']) for o in bs if o['bi'] == 'explicit')]

    @staticmethod
    def found_gap(ex):
        """The issue that makes a call's implicit arguments written: a call bound by `<-` has
        nothing expected of it; any other, an alias in its result's type."""
        if (ex or {}).get('action'):
            return 'bound-call-type-argument-fixed-by-later-use'
        return 'type-function-result-hides-type-argument'

    def model_call(self, cname, c, ordered, named_docs, dotted, bare, ex=None):
        owner = cname.rsplit('.', 1)[0]
        oc = self.const(owner)
        short = plain_name(cname.rsplit('.', 1)[1])
        path = self.hpath(cname)
        given = (ex or {}).get('a', []) if (ex or {}).get('c') == cname else []
        generic = [j for j, b in enumerate(c['binders']) if b['bi'] == 'implicit' and b['tyHead'] == '$sort']
        unfixed = self.unfixed_generics(c)
        if (ex or {}).get('action') and len(given) == len(c['binders']):
            # bound by `<-`, where nothing is expected of the call: those its arguments leave
            # open too
            unfixed = sorted(set(unfixed) | {j for j in ex.get('loose', ()) if j in generic})
        if (unfixed and len(given) == len(c['binders'])
                and all(given[j] is not None for j in generic)
                and self.is_alias(self.const(c['retHead']))):
            # Lean has the type parameters from the type the call is expected at, through the
            # alias its result is written with, or from where a bound call's result is used;
            # Heather is given them (issues/type-function-result-hides-type-argument.md,
            # issues/bound-call-type-argument-fixed-by-later-use.md)
            self.workarounds.add(self.found_gap(ex))
            targs = [self.ty_expr(given[j]).doc for j in generic]
            path = cat(path, '<', *sum(([', ', t] if k else [t] for k, t in enumerate(targs)), []), '>')
        values = self.unfixed_values(c)
        if (ex or {}).get('action'):
            # bound by `<-`: an implicit value the result's type names that no argument fixes
            values = [j for j in sorted(set(values) | set(ex.get('loose', ())))
                      if c['binders'][j]['tyHead'] != '$sort' and self.mentions(c.get('retX'), c['binders'][j]['n'])
                      and j < len(given) and given[j] is not None]
        if (values and not bare and len(given) == len(c['binders'])
                and self.is_alias(self.const(c['retHead']))):
            # the same for an implicit value, given by name
            self.workarounds.add(self.found_gap(ex))
            named_docs = named_docs + [cat(local_name(c['binders'][j]['n']) + ' := ', self.ty_expr(given[j]).doc)
                                       for j in values]
        docs = [a.doc for a in ordered] + named_docs
        expl = self.explicit(c)
        if bare or (not expl and not docs):
            # a constant, or a function passed as a value
            return E(path)
        ri = self.recv_index(cname, c)
        if owner == 'X86.Bits':
            if cname not in BITS_PATH and ri is not None:
                recv = ordered[ri]
                rest = ordered[:ri] + ordered[ri + 1:]
                return E(call(cat(par(recv, P_POST).doc, '.' + short), [a.doc for a in rest] + named_docs))
            return E(call(path, docs))
        if oc is not None and oc['kind'] == 'induct' and dotted and ri is not None:
            recv = ordered[ri]
            rest = ordered[:ri] + ordered[ri + 1:]
            return E(call(cat(par(recv, P_POST).doc, '.' + short), [a.doc for a in rest] + named_docs))
        if self.is_alias(oc):
            self.workarounds.add('alias-members-not-dot-callable')
        e = E(call(path, docs))
        e.head_docs = (path, docs)    # so that arguments past the parameters join the same list
        return e

    def type_at(self, pattern, actual, var):
        """The part of the type `actual` that stands where `pattern` has the variable `var`."""
        if pattern.get('v') == var and not pattern.get('a'):
            return actual
        if 'c' in pattern and pattern.get('c') == actual.get('c') and len(pattern['a']) == len(actual.get('a', [])):
            for q, a in zip(pattern['a'], actual['a']):
                r = self.type_at(q, a, var)
                if r is not None:
                    return r
        return None

    def type_app(self, cname, c, args):
        name = self.type_name(cname)
        if not args:
            return E(name)
        expl = self.explicit(c)
        if c['kind'] == 'induct':
            etas = []
            if c['nindices'] and len(args) < len(expl):
                # a relation without its last indices is the relation between them
                etas = [self.fresh_name() for _ in range(len(expl) - len(args))]
                args = list(args) + [E(v) for v in etas]
            given = {b['n']: a for a, b in zip(args, expl) if b['tyHead'] == '$sort'}
            vargs = [a for a, b in zip(args, expl) if b['tyHead'] != '$sort']
            targs = []
            for b in c['binders']:
                if b['tyHead'] != '$sort' or b['bi'] not in ('explicit', 'implicit'):
                    continue
                if b['n'] in given:
                    targs.append(given[b['n']])
                    continue
                # a type argument Lean left to be found: read it off an argument's type
                found = None
                for a, q in zip(args, expl):
                    if a.ty is not None and q.get('tyX') is not None:
                        found = self.type_at(q['tyX'], a.ty, b['n'])
                        if found is not None:
                            break
                if found is None:
                    if given:
                        self.todo(f'a type argument of {cname} that no argument shows')
                    targs = []
                    break
                targs.append(self.ty_expr(found))
            if cname in HAND_FUNCTIONS:
                targs = []     # a function there, whose type parameters its arguments give
            tests = [b for b in c['binders'] if b['bi'] == 'inst' and b['tyHead'] == 'DecidableEq']
            if tests:
                self.need('x86::base::prelude')
                vargs = [E('DecEq::of()')] * len(tests) + vargs
            d = cat(name)
            if targs:
                d = cat(d, '<', fill([a.doc for a in targs]), '>')
            if vargs:
                d = call(d, [a.doc for a in vargs])
            if etas:
                return E(cat('λ ' + ' '.join(etas) + ' => ', d), P_LOW)
            return E(d)
        return E(call(name, [a.doc for a in args]))

    # ------------------------------------------------------------ terms

    def term(self, n):
        e = self.term_of(n)
        if e.ty is None:
            i = self.info(n)
            e.ty = i.get('tyX') if i is not None else None
        return e

    def term_of(self, n):
        k = kind(n)
        if k is None:
            if n is not None and 'i' in n:
                return self.ident(n)
            self.todo('unexpected token', n)
        h = getattr(self, SPECIAL.get(k) or 't_' + re.sub(r'\W', '_', k), None)
        if h is None:
            op = OPS.get(k)
            if op:
                return self.operator(n, k, op)
            self.todo(f'no rule for {k}', n)
        return h(n)

    def ident(self, n):
        base, fields = self.ident_chain(n)
        if not fields:
            return self.base_expr(base)
        e = self.base_expr(base)
        for name, cname in fields:
            e = self.field_step(e, name, cname)
        return e

    def head_and_recv(self, f):
        """The function part of an application: (constant, receiver, local)."""
        k = kind(f)
        if k is None and 'i' in f:
            base, fields = self.ident_chain(f)
            if not fields:
                if base[0] == 'const':
                    return base[1], None, None
                return None, None, self.base_expr(base)
            e = self.base_expr(base)
            for name, cname in fields[:-1]:
                e = self.field_step(e, name, cname)
            name, cname = fields[-1]
            if cname is None or cname.startswith('$'):
                self.todo(f'unresolved field .{name}', f)
            return cname, e, None
        if k == 'Term.dotIdent':
            i = self.info(f)
            if i is None or i['head'].startswith('$'):
                self.todo('unresolved dot identifier', f)
            return i['head'], None, None
        if k == 'Term.proj':
            recv = self.term(kids(f)[0])
            field = kids(f)[2]
            if kind(field) == 'fieldIdx':
                return None, None, self.t_Term_proj(f)
            steps = self.field_steps(field, f)
            for name, cname in steps[:-1]:
                recv = self.field_step(recv, name, cname)
            return steps[-1][1], recv, None
        if k == 'Term.paren':
            return self.head_and_recv(kids(f)[1])
        return None, None, self.term(f)

    def applied(self, f, arg):
        """`f <| arg` and `arg |> f` are Lean's spellings of the application `f arg`: the call
        is printed as if written so, with `arg` after the arguments `f` already has."""
        if kind(f) == 'Term.app':
            head, argnode = kids(f)
            return {'k': 'Lean.Parser.Term.app', 'a': [head, {'k': 'null', 'a': kids(argnode) + [arg]}]}
        return {'k': 'Lean.Parser.Term.app', 'a': [f, {'k': 'null', 'a': [arg]}]}

    def t_pipe_left(self, n):
        f, _, arg = kids(n)
        return self.term(self.applied(self.unparen(f), arg))

    def t_pipe_right(self, n):
        arg, _, f = kids(n)
        return self.term(self.applied(self.unparen(f), arg))

    def t_index_opt(self, n):
        """`xs[i]?` on a list: `xs.nth(i)`, the element at `i` or `none` past the end."""
        ks = kids(n)
        coll, idx = ks[0], ks[3]
        tx = (self.info(n) or {}).get('tyX') or {}
        xs = self.term(coll)
        if (xs.ty or {}).get('c') != 'List' or tx.get('c') != 'Option':
            self.todo('an optional index into other than a list', n)
        return E(call(cat(par(xs, P_POST).doc, '.nth'), [self.term(idx).doc]), P_POST)

    def unpinned_domains(self, f, argnode, n=None):
        """The positions of the arguments that are functions whose domain names an implicit
        argument of the function called that no other argument's type names: Lean learns it
        from the function's body, and Heather from its binder's type."""
        f = self.unparen(f)
        if kind(f) is not None or 'i' not in f or '.' in f['i'] and self.ident_chain(f)[1]:
            return set()
        i = self.info(f)
        c = self.const(i['head']) if i else None
        if c is None or c['kind'] != 'defn':
            return set()
        implicit = {b['n'] for b in c['binders'] if b['bi'] in ('implicit', 'strictImplicit')}
        expl = self.explicit(c)

        def names(x):
            if isinstance(x, dict):
                return ({x['v']} if 'v' in x else set()).union(*[names(y) for y in x.values()])
            if isinstance(x, list):
                return set().union(*[names(y) for y in x])
            return set()
        out = set()
        for j, b in enumerate(expl):
            dom = (b.get('tyX') or {}).get('pi')
            if not dom:
                continue
            # what another argument's type names is pinned by that, and what the result's
            # names by the type expected of the call, where Lean had one
            expected = (self.info(n) or {}).get('exp', '') if n is not None else ''
            if n is not None and n.get('_unexpected'):
                expected = ''
            pinned = names(c.get('retX')) if expected and '?' not in expected else set()
            others = set().union(pinned, *[names(o.get('tyX')) for k, o in enumerate(expl) if k != j])
            if (names(dom) & implicit) - others:
                out.add(j)
        args = [a for a in kids(argnode) if kind(a) != 'Term.namedArgument']
        return {j for j in out if j < len(args) and kind(self.unparen(args[j])) == 'Term.fun'}

    def t_Term_app(self, n):
        f, argnode = kids(n)
        args, named = [], []
        for j in self.unpinned_domains(f, argnode, n):
            self.unparen([a for a in kids(argnode) if kind(a) != 'Term.namedArgument'][j])['_typed'] = True
        for a in kids(argnode):
            if kind(a) == 'Term.namedArgument':
                named.append((kids(a)[1]['i'], self.term(kids(a)[3])))
            else:
                args.append(self.ascribed(self.term(a), a))
        cname, recv, local = self.head_and_recv(f)
        if cname in ('Min.min', 'Max.max') and recv is None and len(args) == 2:
            # a class function in Lean; here the function of the type it is used at
            i = self.info(n)
            if i is None or i['tyHead'] != 'Nat':
                self.todo(f'{cname} at a type other than Nat', n)
            self.need('nat')
            return E(call(cat(par(args[0], P_POST).doc, '.' + cname.split('.')[1]), [args[1].doc]))
        if cname is not None:
            ex = (self.info(n) or {}).get('exX')
            if ex is None and span(n) in self.actions:
                ex = self.found_from_type(cname, self.info(n))
                if ex is not None and recv is None:
                    ex['loose'] = self.loose_generics(self.const(cname), self.arg_nodes(argnode))
            return self.emit_call(cname, recv, args, named, dotted=recv is not None, ex=ex)
        return E(call(par(local, P_POST).doc, [a.doc for a in args] + [cat(local_name(k) + ' := ', v.doc)
                                                                         for k, v in named]))

    def t_Term_dotIdent(self, n):
        i = self.info(n)
        if i is None or i['head'].startswith('$'):
            self.todo('unresolved dot identifier', n)
        return self.emit_call(i['head'], None, [], [], ex=i.get('exX'))

    def t_Term_proj(self, n):
        recv = self.term(kids(n)[0])
        field = kids(n)[2]
        if kind(field) == 'fieldIdx':
            idx = kids(field)[0]['t'] if kids(field) else field.get('t')
            self.need('pair')
            return E(cat(par(recv, P_POST).doc, '.fst' if idx == '1' else '.snd'))
        for name, cname in self.field_steps(field, n):
            recv = self.field_step(recv, name, cname)
        return recv

    def field_steps(self, field, n):
        """The fields a projection's name goes through (`a.b` after `(e).` is one token), each
        with the constant Lean resolved it to."""
        out = []
        pos = field['p']
        for comp in field['raw'].split('.'):
            end = pos + len(comp.encode())
            fi = self.infos.get((pos, end), [])
            head = self.own_field(comp, fi[0]['head']) if fi else None
            if head is None or head.startswith('$'):
                self.todo('unresolved projection', n)
            out.append((comp, head))
            pos = end + 1
        return out

    def t_Term_paren(self, n):
        inner = kids(n)[1]
        return self.with_cdots(n, lambda: self.term(inner))

    def with_cdots(self, n, build):
        dots = list(self.cdots(n, top=True))
        if not dots:
            return build()
        names = [self.fresh_name() for _ in dots]
        for d, v in zip(dots, names):
            d['_cdot'] = v
        body = build()
        return E(cat('λ ' + ' '.join(names) + ' => ', body.doc), P_LOW)

    def cdots(self, n, top=False):
        k = kind(n)
        if k == 'Term.cdot':
            yield n
            return
        if not top and k in ('Term.paren', 'Term.tuple'):
            return
        for c in kids(n):
            yield from self.cdots(c)

    def t_Term_cdot(self, n):
        return E(n['_cdot'])

    def t_Term_tuple(self, n):
        def build():
            body = kids(n)[1]
            elems = kids(body)
            if not elems:
                return E('trivial')        # `()`
            items = [as_bool(self.term(elems[0]))]
            for x in kids(elems[2]):
                if 't' in x:
                    continue
                items.append(as_bool(self.term(x)))
            self.need('pair')
            e = items[-1]
            for it in reversed(items[:-1]):
                e = E(call('Pair', [it.doc, e.doc]))
            return e
        return self.with_cdots(n, build)

    def t_num(self, n):
        lit = kids(n)[0]['t']
        i = self.info(n)
        if i is not None and i['tyW'] == 'BitVec':
            return self.bits_literal(lit, i['ty'])
        if i is not None and i['tyHead'] == 'Int':
            self.need('int')
        return E(lit)

    def bits_literal(self, lit, ty):
        m = re.fullmatch(r'(?:X86\.)?(?:Bits|BitVec) (\d+)', ty)
        self.need('x86::base::bits')
        if m:
            return E(call('Bits::ofNat', [T(m.group(1)), T(lit)]))
        self.need('bitvec')
        return E(call('BitVec::ofNat', [T(lit)]))

    def t_bits_lit(self, n):
        value, _, width = kids(n)
        self.need('x86::base::bits')
        return E(call('Bits::ofNat', [self.term(width).doc, self.term(value).doc]))

    def t_str(self, n):
        return E(kids(n)[0]['t'])

    def t_Term_hole(self, n):
        """`_` where Lean works a term out. Heather has no such term, so what Lean put there is
        written."""
        i = self.info(n)
        if i is None or i.get('exX') is None:
            self.todo('a hole in a term', n)
        self.workarounds.add('term-hole-argument')
        return self.ty_expr(i['exX'])

    def t_list_lit(self, n):
        """`[a, b, c]`."""
        elems = [x for x in kids(kids(n)[1]) if 't' not in x]
        self.need('list')
        if not elems:
            return E('Nil')
        e = E(cat('[', nest(fill([self.term(x).doc for x in elems])), ']'))
        e.listlit = True     # a `let` of it is given its type: a collection literal is only checked
        return e

    def t_Term_anonymousCtor(self, n):
        i = self.info(n)
        elems = [x for x in kids(kids(n)[1]) if 't' not in x]
        if i is None:
            self.todo('anonymous constructor of an unknown type', n)
        args = [self.term(x) for x in elems]
        head = i['tyHead']
        tc = self.const(head)
        if head == 'Prod':
            self.need('pair')
            e = args[-1]
            for a in reversed(args[:-1]):
                e = E(call('Pair', [a.doc, e.doc]))
            return e
        if tc is not None and tc['kind'] == 'induct' and len(tc['ctors']) == 1:
            ctor = self.const(tc['ctors'][0])
            if ctor is not None and ctor['nfields'] == len(args):
                return E(call(self.type_name(head) if tc['isStruct'] else self.ctor_name(tc['ctors'][0]),
                              [a.doc for a in args]))
        self.todo(f'anonymous constructor of {head}', n)

    def t_Term_structInst(self, n):
        parts = kids(n)
        src = kids(parts[1])
        fields = kids(kids(parts[2])[0])
        items = []
        for f in fields:
            if kind(f) != 'Term.structInstField':
                continue
            lval, rest = kids(f)[0], kids(f)[1]
            path = kids(lval)[0]['i'].split('.') + [self.text(x).lstrip('.') for x in kids(kids(lval)[1])]
            if not kids(rest):
                value = E(local_name(path[-1]))       # `{ a, b }`
            else:
                fdef = kids(rest)[2]
                value = self.term(kids(fdef)[2])
            items.append((path, value))
        i = self.info(n)
        if i is None:
            self.todo('structure instance of an unknown type', n)
        items, lets = self.parent_parts(i['tyHead'], items)
        if not src:
            tname = self.type_name(i['tyHead'])
            for path, _ in items:
                if len(path) > 1:
                    self.todo('a field path in a structure instance without `with`', n)
            e = E(call(tname, [cat(local_name(p[0]) + ' := ', v.doc) for p, v in items]))
        else:
            source = self.term(kids(src[0])[0] if is_null(src[0]) else src[0])
            e = self.with_update(source, items)
        if lets:
            e = E(blk(cat(*[cat('let ' + v + ' = ', d.doc, ';', HARD) for v, d in lets], e.doc)))
        return e

    def parent_parts(self, tname, items):
        """A structure's part that is a structure it extends (`toPhysFrame := frame`) is written
        as that structure's fields, each read from the value, which is bound first unless it is a
        name. Heather flattens a parent's fields and has no name for the part as a whole."""
        c = self.const(tname) or {}
        parts = {q['proj'].rsplit('.', 1)[1]: q['struct'] for q in c.get('parents', [])}
        out, lets = [], []
        for path, value in items:
            if len(path) != 1 or path[0] not in parts:
                out.append((path, value))
                continue
            self.workarounds.add('record-parent-part-not-written-whole')
            v = render(value.doc, 10 ** 6)
            if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', v):
                short = parts[path[0]].rsplit('.', 1)[1]
                name = short[0].lower() + short[1:]
                if name in self.locals_in_decl:
                    name = self.fresh_name()
                self.locals_in_decl.add(name)
                lets.append((name, value))
                v = name
            for f in (self.const(parts[path[0]]) or {}).get('flat', []):
                out.append(([f], E(v + '.' + local_name(f))))
        return out, lets

    def with_update(self, source, items):
        """`{ s with a := x, b.c := y }` as `s with { a = x, b = s.b with { c = y } }`."""
        groups = []
        nested = {}
        for path, value in items:
            if len(path) == 1:
                groups.append((path[0], value))
            elif path[0] in nested:
                # `b.c := y, b.d := z` update the one field `b`
                nested[path[0]].append((path[1:], value))
            else:
                nested[path[0]] = [(path[1:], value)]
                groups.append((path[0], nested[path[0]]))
        groups = [(f, self.with_update(E(cat(par(source, P_POST).doc, '.' + local_name(f))), v))
                  if isinstance(v, list) else (f, v) for f, v in groups]
        body = fill([cat(local_name(f) + ' = ', v.doc) for f, v in groups])
        return E(cat(par(source, P_POST).doc, ' with { ', nest(body), ' }'), P_LOW + 1)

    def t_Term_fun(self, n):
        body = kids(n)[1]
        if kind(body) == 'Term.basicFun':
            binders, _ty, _arrow, rhs = kids(body)
            names = []
            wraps = []
            for b in kids(binders):
                if kind(b) is None and 'i' in b:
                    names.append(local_name(b['i']))
                    self.locals_in_decl.add(names[-1])
                    bi = [i for i in self.infos.get(span(b), []) if i.get('binder')]
                    if n.get('_typed') and bi and bi[0].get('tyX') is not None:
                        names[-1] = render(cat('(' + names[-1] + ': ', self.ty_expr(bi[0]['tyX']).doc, ')'),
                                           10 ** 6)
                elif kind(b) == 'Term.hole':
                    names.append('_')
                elif kind(b) == 'Term.typeAscription':
                    _open, inner, _colon, ty, _close = kids(b)
                    # `fun (x y : T)` is read as the ascription of the application `x y`
                    named = [kids(inner)[0]] + kids(kids(inner)[1]) if kind(inner) == 'Term.app' else [inner]
                    if any(kind(x) is not None or 'i' not in x for x in named) or not kids(ty):
                        self.todo('an annotated lambda binder that is not a name', n)
                    for x in named:
                        self.locals_in_decl.add(local_name(x['i']))
                        names.append(render(cat('(' + local_name(x['i']) + ': ', self.prop(kids(ty)[0]).doc, ')'),
                                            10 ** 6))
                elif kind(b) == 'Term.paren':
                    self.todo('an annotated lambda binder', n)
                else:
                    v = self.fresh_name()
                    names.append(v)
                    wraps.append((v, b))
            e = self.term(rhs)
            for v, patn in reversed(wraps):
                e = E(self.match_doc(E(v), [(self.pat(patn), e)]), P_LOW)
            out = E(cat('λ ' + ' '.join(names) + ' => ', e.doc), P_LOW)
            out.fun = True
            return out
        if kind(body) == 'Term.matchAlts':
            rows = self.match_rows(body, self.term)
            names = [self.fresh_name() for _ in rows[0][0]]
            e = self.match_build([E(v) for v in names], rows)
            return E(cat('λ ' + ' '.join(names) + ' => ', e.doc), P_LOW)
        self.todo('a pattern-matching lambda', n)

    def t_termIfThenElse(self, n):
        branches = []
        e = E(group(self.if_chain(n, branches)), P_LOW)
        # Whose branches are comparisons is a proposition too unless a Bool is expected of it.
        e.cmp = any(b.cmp for b in branches)
        # Whose branches are all lists written out, or values made pure, has its type only
        # from where it is used: a `let` of it is given its type, and an argument is ascribed
        e.unanchored = self.unanchored(n)
        return e

    def unanchored(self, x):
        """A list written out, or a value made pure, or an `if` of them: what Heather checks
        and does not infer (a collection literal waits for its container)."""
        x = self.unparen(x)
        k = kind(x)
        if k == '«term[_]»':
            return True
        if k == 'Term.app' and kids(x)[0].get('i') in ('pure', 'Pure.pure'):
            return True
        if k == 'termIfThenElse':
            return self.unanchored(kids(x)[3]) and self.unanchored(kids(x)[5])
        return False

    def ascribed(self, e, node):
        """`e` with Lean's type of `node` written on it, where nothing else gives it one."""
        i = self.info(node)
        if not getattr(e, 'unanchored', False) or i is None or i.get('tyX') is None:
            return e
        return E(cat('(', e.doc, ': ', self.ty_expr(i['tyX']).doc, ')'))

    def if_chain(self, n, branches=None):
        branches = [] if branches is None else branches
        _if, c, _then, a, _else, b = kids(n)
        cond = self.term(c)
        then = self.term(a)
        branches.append(then)
        d = cat('if ', cond.doc, ' ', blk(then.doc), ' else ')
        if kind(b) == 'termIfThenElse':
            return cat(d, self.if_chain(b, branches))
        last = self.term(b)
        branches.append(last)
        return cat(d, blk(last.doc))

    def t_Term_let(self, n):
        stmts, final = self.let_chain(n)
        return E(self.block(stmts, final))

    def block(self, stmts, final):
        parts = []
        for st in stmts:
            parts += [st, HARD]
        return blk(cat(*parts, final.doc))

    def let_chain(self, n):
        """`let x := e; body`, repeated, as statements and a last expression."""
        stmts = []
        while kind(n) == 'Term.let':
            decl = kids(kids(n)[2])[0]
            if kind(decl) == 'Term.letPatDecl' and self.tuple_parts(kids(decl)[0]) is not None:
                stmts += self.tuple_stmts(kids(decl)[0], self.term(kids(decl)[-1]).doc)
                n = kids(n)[4]
                continue
            if kind(decl) != 'Term.letIdDecl':
                self.todo('a destructuring let', n)
            lid, binders, ty, _eq, val = kids(decl)
            if kids(binders):
                self.todo('a local function', n)
            name = local_name(kids(lid)[0]['i'])
            self.locals_in_decl.add(name)
            stmts.append(self.let_stmt(name, ty, self.term(val), bound=kids(lid)[0]))
            n = kids(n)[4]
        return stmts, self.term(n)

    def tuple_parts(self, n, path=''):
        """The names a pattern `(a, b, c)` binds, each with the way to it in the value, or None
        if it is another kind of pattern. `(a, b, c)` is `(a, (b, c))`."""
        if kind(n) == 'Term.hole':
            return []
        if kind(n) is None and 'i' in n and self.is_var(n):
            return [(local_name(n['i']), path)]
        if kind(n) not in ('Term.tuple', 'Term.anonymousCtor'):
            return None
        if kind(n) == 'Term.anonymousCtor':
            i = self.info(n)
            if i is None or i['tyHead'] != 'Prod':
                return None
            elems = [x for x in kids(kids(n)[1]) if 't' not in x]
        else:
            inner = kids(kids(n)[1])
            if not inner:
                return None
            elems = [inner[0]] + [x for x in kids(inner[2]) if 't' not in x]
        out = []
        for j, x in enumerate(elems):
            last = j == len(elems) - 1
            sub = self.tuple_parts(x, path + '.snd' * j + ('' if last else '.fst'))
            if sub is None:
                return None
            out += sub
        return out

    def tuple_elems(self, n):
        """The parts of a tuple pattern, `(a, b, c)` as `[a, b, c]`."""
        if kind(n) == 'Term.anonymousCtor':
            return [x for x in kids(kids(n)[1]) if 't' not in x]
        inner = kids(kids(n)[1])
        return [inner[0]] + [x for x in kids(inner[2]) if 't' not in x]

    def tuple_stmts(self, n, value, arrow=' = '):
        """`let (a, b) = e;` for a tuple pattern. `(a, b, c)` is `(a, (b, c))`, and Heather's
        pattern is flat, so the rest of a longer tuple, or a tuple inside one, is named and
        taken apart by a `let` of its own."""
        self.need('pair')
        out = []
        comps = self.tuple_elems(self.unparen(n))
        later = []

        def binder(x):
            x = self.unparen(x)
            if kind(x) == 'Term.hole':
                return '_'
            if kind(x) is None and 'i' in x:
                nm = local_name(x['i'])
                self.locals_in_decl.add(nm)
                return nm
            nm = self.fresh_name()
            later.append((x, nm))
            return nm
        while True:
            left = binder(comps[0])
            if len(comps) == 2:
                right = binder(comps[1])
            else:
                right = self.fresh_name()
            out.append(cat('let (' + left + ', ' + right + ')' + arrow, value, ';'))
            arrow = ' = '
            if len(comps) == 2:
                break
            comps, value = comps[1:], cat(right)
        if later or len(self.tuple_elems(self.unparen(n))) > 2:
            self.workarounds.add('nested-let-pattern')
        for x, nm in later:
            out += self.tuple_stmts(x, cat(nm))
        return out

    def let_stmt(self, name, ty, value, arrow=' = ', bound=None):
        tydoc = cat(': ', self.term(kids(kids(ty)[0])[1]).doc) if kids(ty) else None
        if tydoc is None and bound is not None and (getattr(value, 'fun', False) or getattr(value, 'branch', False)
                                                     or getattr(value, 'unanchored', False)
                                                     or getattr(value, 'listlit', False)):
            # Without its type a function's body is read with nothing expected of it, and a
            # comparison there is then a proposition.
            bi = [i for i in self.infos.get(span(bound), []) if i.get('binder')] or self.infos.get(span(bound), [])
            if bi and bi[0].get('tyX') is not None:
                tydoc = cat(': ', self.ty_expr(bi[0]['tyX']).doc)
        if tydoc is None and value.cmp and arrow == ' = ':
            tydoc = cat(': Bool')
        if getattr(value, 'nested', False):
            value = par(value, P_POST)
        return cat('let ' + name, tydoc, arrow, value.doc, ';')

    def t_Term_match(self, n):
        discrs = [d for d in kids(kids(n)[4]) if kind(d) == 'Term.matchDiscr'] or \
            [d for d in kids(kids(n)[3]) if kind(d) == 'Term.matchDiscr']
        scruts = []
        for discr in discrs:
            d = kids(discr)
            if kids(d[0]):
                self.todo('a match that names its equation', n)
            scruts.append(self.term(d[1]))
        alts = next(p for p in kids(n) if kind(p) == 'Term.matchAlts')
        return self.match_build(scruts, self.match_rows(alts, self.term))

    def match_rows(self, alts_node, rhs_of):
        """The rows of a match: the patterns of each, one per value matched, and its result. A
        row that offers several patterns is one row for each."""
        rows = []
        for alt in kids(kids(alts_node)[0]):
            _bar, pats, _arrow, rhs = kids(alt)
            if kind(rhs) == 'Term.do':
                rhs['_arm'] = True
            before = len(self.holes)
            result = rhs_of(rhs)
            # the unnamed values this result uses, for a `_` of the row to name (`hole_pat`)
            result.hyg = {v for how, v in self.holes[before:] if how == 'ref'}
            for alternative in kids(pats):
                if 't' in alternative:
                    continue
                rows.append(([p for p in kids(alternative) if 't' not in p], result))
        return rows

    def is_var(self, n):
        n = self.unparen(n)
        if n is None or kind(n) is not None or 'i' not in n:
            return False
        base, fields = self.ident_chain(n)
        if base[0] == 'const' and not fields:
            c = self.const(base[1])
            if c and c['kind'] == 'ctor':
                return False
        return True

    def is_hole(self, n):
        return kind(self.unparen(n)) == 'Term.hole'

    def named(self, name, value, rhs):
        """`rhs` with `name` standing for `value`."""
        if render(value.doc, 10 ** 6) == name:
            return rhs
        return E(self.block([cat('let ' + name + ' = ', value.doc, ';')], rhs))

    def match_build(self, scruts, rows, stmts=None):
        """A match of `scruts` against rows of patterns. Heather matches one value, and an arm is
        a constructor pattern or `_`; so a value every row only names is not matched, a row
        that names the whole of the one value matched is `_` with the name bound in it, and
        several values are matched as a pair."""
        pre = []
        simple = []
        for sc in scruts:
            if re.fullmatch(r'\w+', render(sc.doc, 10 ** 6)):
                simple.append(sc)
            else:
                v = self.fresh_name()
                if getattr(sc, 'action', None) is not None:
                    pre.append(cat('let ' + v + ' <- ', sc.action, ';'))
                else:
                    pre.append(cat('let ' + v + ' = ', sc.doc, ';'))
                simple.append(E(v))
        cols = []
        rows = [(ps, rhs) for ps, rhs in rows]
        for j in range(len(simple)):
            col = [ps[j] for ps, _ in rows]
            if all(self.is_var(q) or self.is_hole(q) for q in col):
                rows = [(ps, self.named(local_name(self.unparen(ps[j])['i']), simple[j], rhs)
                         if self.is_var(ps[j]) else rhs) for ps, rhs in rows]
            else:
                cols.append(j)
        if not cols:
            # Every row takes any value, so the first does. The source has one such row; more
            # come from `matrix_match`, which repeats the rows that take any value in each arm.
            body = rows[0][1]
        elif len(cols) == 1:
            j = cols[0]
            arms = []
            if self.recursive and any(self.deep(ps[j]) for ps, _ in rows):
                # a pattern inside a constructor's is matched in that constructor's arm
                self.workarounds.add('deep-pattern-refused-in-recursive-match')
                body = self.matrix_match(simple, cols, rows)
            else:
                done = set()
                for ps, rhs in rows:
                    if (self.is_var(ps[j]) or self.is_hole(ps[j])) and self.covers(done):
                        break     # the rows before took every constructor: this one is for other values
                    if self.is_var(ps[j]):
                        arms += self.rest_arms(simple[j], ps[j], rhs, done)
                        break
                    if self.is_hole(ps[j]):
                        # `| _ => .low .rdx` at `Reg size`: the value matched is the field Lean
                        # fills, so the arm names it
                        used = getattr(rhs, 'hyg', set())
                        if len(used) == 1:
                            # the value matched is the value of the arm's `_`: the scrutinee
                            self.hygienic_alias[next(iter(used))] = render(simple[j].doc, 10 ** 6)
                        arms.append((cat('_'), rhs))
                        break
                    sp = self.ctor_split(ps[j])
                    if sp is not None and not self.deep(ps[j]):
                        done.add(sp[0])
                    arms.append((self.row_pat(ps[j], rhs), rhs))
                body = E(self.match_doc(simple[j], arms), P_LOW)
        elif self.dependent(simple, cols) or self.recursive:
            # A recursive function descends by a match on one of its own parameters, and a value
            # whose type names another is matched where that other is known: one inside another.
            body = self.matrix_match(simple, cols, rows)
        else:
            self.need('pair')
            self.workarounds.add('match-on-several-values')

            def pair(items):
                d = items[-1]
                for it in reversed(items[:-1]):
                    d = call('Pair', [it, d])
                return d
            arms = [(pair([self.row_pat(ps[j], rhs) for j in cols]), rhs) for ps, rhs in rows]
            body = E(self.match_doc(E(pair([simple[j].doc for j in cols])), arms), P_LOW)
        if pre and stmts is not None:
            # in a `do` block the names are statements of the block itself
            stmts += pre
            return body
        if pre:
            return E(self.block(pre, body))
        return body

    def dependent(self, simple, cols):
        """Whether the type of one of the values matched names another of them: `v: Req::Ans(q)`
        beside `q`. A pair of such values has no type whose constructors Heather can read the
        second's patterns against, so they are matched one inside the other, and in the arm
        of `q`'s constructor the type of `v` is known."""
        names = {render(simple[j].doc, 10 ** 6) for j in cols}

        def mentions(x):
            if isinstance(x, dict):
                if x.get('v') in names:
                    return True
                return any(mentions(v) for v in x.values())
            if isinstance(x, list):
                return any(mentions(v) for v in x)
            return False
        return any(mentions(getattr(simple[j], 'ty', None)) for j in cols)

    def covers(self, done):
        """Whether the constructors `done` are all of their type's."""
        if not done:
            return False
        tname = next(iter(done)).rsplit('.', 1)[0]
        tc = self.const(tname)
        ctors = tc['ctors'] if tc is not None and tc.get('kind') == 'induct' else CORE_CTOR_LISTS.get(tname)
        return ctors is not None and set(ctors) <= done

    def descends(self, scrut):
        """Whether `scrut` may be what the function's recursion descends on: the parameter Lean's
        structural recursion takes, where the dump says which."""
        return self.rec_name is None or render(scrut.doc, 10 ** 6) == self.rec_name

    def matrix_match(self, simple, cols, rows):
        """Several values matched one inside another: the first by its constructor, and in the
        arm of each constructor the rows that take it, or any value, go on to match its fields
        and the other values. An arm `_` takes the rows that take any first value, if the type
        has constructors no row names. In a function that calls itself a row's name for the
        value matched is that constructor of the arm's fields
        (issues/fn-recursion-means-the-function.md)."""
        j, others = cols[0], cols[1:]
        hole = {'k': 'Lean.Parser.Term.hole', 'a': []}

        def any_value(q):
            return self.is_var(q) or self.is_hole(q)

        order, splits = [], []
        for ps, _ in rows:
            q = ps[j]
            sp = None if any_value(q) else self.ctor_split(q)
            if sp is None and not any_value(q):
                self.todo('a pattern that is not a constructor, in a match on several values', q)
            splits.append(sp)
            if sp is not None and sp[0] not in order:
                order.append(sp[0])
        tname = order[0].rsplit('.', 1)[0]
        tc = self.const(tname)
        ctors = tc['ctors'] if tc is not None else CORE_CTOR_LISTS.get(tname)

        def reads(q, rhs):
            return self.is_var(q) and re.search(r'\b' + re.escape(local_name(self.unparen(q)['i'])) + r'\b',
                                                render(rhs.doc, 10 ** 6))

        descends = self.recursive and self.descends(simple[j])

        def rebuild(q, value, rhs):
            """`rhs` of a row that names the value matched, in an arm where it is `value`."""
            name = local_name(self.unparen(q)['i'])
            if not descends:
                return self.named(name, simple[j], rhs)
            if not reads(q, rhs):
                return rhs
            self.workarounds.add('fn-recursion-means-the-function')
            ti = self.info(self.unparen(q))
            ty = cat(': ', self.ty_expr(ti['tyX']).doc) if ti and ti.get('tyX') is not None else cat()
            return E(self.block([cat('let ' + name, ty, ' = ', value, ';')], rhs))

        def field_names(cname, group, n):
            rebuilt = descends and any(sp is None and reads(q, rhs) for sp, q, _, rhs in group)
            names = []
            for f in range(n):
                given = {local_name(self.unparen(sp[1][f])['i']) for sp, _, _, _ in group
                         if sp is not None and self.is_var(sp[1][f])}
                if not given and not rebuilt and all(sp is None or self.is_hole(sp[1][f]) for sp, _, _, _ in group):
                    names.append('_')
                    continue
                name = given.pop() if len(given) == 1 else self.fresh_name()
                self.locals_in_decl.add(name)
                names.append(name)
            return names

        def arm(cname, n, group):
            names = field_names(cname, group, n)
            value = call(self.ctor_name(cname), [cat(x) for x in names]) if n else cat(self.ctor_name(cname))
            sub = []
            for sp, q, rest, rhs in group:
                if sp is not None:
                    sub.append((sp[1] + rest, rhs))
                else:
                    sub.append(([hole] * n + rest, rebuild(q, value, rhs) if self.is_var(q) else rhs))
            inner = self.match_build([E(x) for x in names] + [simple[c] for c in others], sub)
            return value, inner

        def arity(cname):
            c = self.const(cname)
            if c is None:
                return CORE_ARITY.get(cname)
            return len(c['binders']) - c['nparams']

        arms = []
        for cname in order:
            group = []
            n = None
            for (ps, rhs), sp in zip(rows, splits):
                if sp is not None and sp[0] != cname:
                    continue
                if sp is not None:
                    n = len(sp[1])
                group.append((sp, ps[j], [ps[c] for c in others], rhs))
            arms.append(arm(cname, n, group))
        left = [c for c in ctors if c not in order] if ctors is not None else None
        defaults = [(sp, ps[j], [ps[c] for c in others], rhs) for (ps, rhs), sp in zip(rows, splits) if sp is None]
        if defaults and left != []:
            if left is not None and descends and any(reads(q, rhs) for _, q, _, rhs in defaults):
                for cname in left:
                    n = arity(cname)
                    if n is None:
                        self.todo(f'constructor {cname} is not in the dump')
                    arms.append(arm(cname, n, defaults))
            else:
                sub = [(rest, self.named(local_name(self.unparen(q)['i']), simple[j], rhs) if self.is_var(q) else rhs)
                       for _, q, rest, rhs in defaults]
                arms.append((cat('_'), self.match_build([simple[c] for c in others], sub)))
        return E(self.match_doc(simple[j], arms), P_LOW)

    def ctor_split(self, n):
        """A constructor pattern as its constructor and the patterns of its fields."""
        n = self.unparen(n)
        k = kind(n)
        if k == 'Term.app':
            f, argnode = kids(n)
            cname, recv, _ = self.head_and_recv(f)
            if cname is not None and recv is None:
                return cname, kids(argnode)
        elif k == 'Term.dotIdent':
            i = self.info(n)
            if i is not None and not i['head'].startswith('$'):
                return i['head'], []
        elif k is None and n is not None and 'i' in n and not self.is_var(n):
            return self.ident_chain(n)[0][1], []
        elif k == 'num' and kids(n)[0]['t'] == '0' and (self.info(n) or {}).get('tyHead', 'Nat') == 'Nat':
            return 'Nat.zero', []
        elif k == '«term_::_»':
            tail = self.unparen(kids(n)[2])
            ti = self.info(tail) if kind(tail) is None and 'i' in tail else None
            tx = ti.get('tyX') if ti else None
            if tx and tx.get('c') == 'List' and tx.get('a') and isinstance(kids(n)[0], dict):
                kids(n)[0]['_ty'] = tx['a'][0]     # the element's type, for a pattern Lean gave none
            return 'List.cons', [kids(n)[0], kids(n)[2]]
        elif k == '«term[_]»' and not [x for x in kids(kids(n)[1]) if 't' not in x]:
            return 'List.nil', []
        elif k == 'Term.anonymousCtor':
            i = self.info(n)
            head = i['tyHead'] if i else (n.get('_ty') or {}).get('c')
            elems = [x for x in kids(kids(n)[1]) if 't' not in x]
            tc = self.const(head) if head else None
            if head == 'Prod' and len(elems) == 2:
                return 'Prod.mk', elems
            if tc is not None and tc['kind'] == 'induct' and len(tc['ctors']) == 1:
                c = self.const(tc['ctors'][0])
                if c is not None and len(c['binders']) - c['nparams'] == len(elems):
                    return tc['ctors'][0], elems
        return None

    def deep(self, n):
        """Whether a pattern looks inside a field of its constructor."""
        sp = self.ctor_split(n)
        return sp is not None and any(not (self.is_var(a) or self.is_hole(a)) for a in sp[1])

    def rest_arms(self, scrut, p, rhs, done):
        """The row `t => e`, which takes whatever the rows before it left. In a function that
        calls itself Heather does not let `e` read the value matched, so there each constructor
        left has an arm, in which `t` is that constructor of the arm's own fields
        (issues/fn-recursion-means-the-function.md), at the type Lean gave `t`, since the fields
        need not name the type's arguments. `done` has the constructors taken."""
        name = local_name(self.unparen(p)['i'])
        plain = [(cat('_'), self.named(name, scrut, rhs))]
        if not self.recursive or not self.descends(scrut) or not done or \
                not re.search(r'\b' + re.escape(name) + r'\b', render(rhs.doc, 10 ** 6)):
            return plain
        first = self.const(next(iter(done)))
        tc = self.const(first['induct']) if first is not None else None
        if tc is None:
            return plain
        self.workarounds.add('fn-recursion-means-the-function')
        arms = []
        for cname in tc['ctors']:
            if cname in done:
                continue
            c = self.const(cname)
            if c is None:
                self.todo(f'constructor {cname} is not in the dump')
            fields = []
            for b in c['binders'][c['nparams']:]:
                f = local_name(b['n'])
                if f in self.locals_in_decl or not re.fullmatch(r'\w+', f):
                    f = self.fresh_name()
                fields.append(f)
            cn = self.ctor_name(cname)
            value = E(call(cn, [cat(f) for f in fields]) if fields else cn)
            ti = self.info(self.unparen(p))
            ty = cat(': ', self.ty_expr(ti['tyX']).doc) if ti and ti.get('tyX') is not None else cat()
            arms.append((value.doc, E(self.block([cat('let ' + name, ty, ' = ', value.doc, ';')], rhs))))
        return arms

    def match_doc(self, scrut, alts):
        arms = []
        for i, (p, e) in enumerate(alts):
            arms += [HARD] if i else []
            arms.append(cat(p, ' => ', e.doc, ','))
        return cat('match ', scrut.doc, ' ', blk(cat(*arms)))

    # ------------------------------------------------------------ do-notation

    def t_Term_do(self, n):
        """A `do` block that is a term: an argument, a λ's body. Its actions run in it, so it
        stays a block of its own wherever it binds one. Printed bare, its `(<- e)` would be
        bound by the block around the call it is an argument of, which is another program."""
        i = self.info(n)
        head = i['tyHead'] if i is not None else None
        if n.get('_arm'):
            # the result of a match arm: its type is the match's, known wherever the match's is
            self.carriers.append(self.carriers[-1] if self.carriers else None)
        else:
            self.carriers.append(head if head in CORE_TYPES or self.is_type_const(self.const(head)) else None)
        before = self.inline_binds
        try:
            stmts, final = self.do_seq(kids(n)[1])
        finally:
            self.carriers.pop()
        if not stmts and self.inline_binds == before:
            return final
        return E(self.block(stmts, final))

    def carrier_arg(self):
        """`M := Sem` for a `Pointed::ret` in a `do` block that is a term. Such a block is
        mostly the argument of a generic function, and where that call's own type is not
        asked for (its result is bound by name, say) Heather checks the block against a type
        with an unknown in it, which it does not read the carrier off."""
        if self.carriers and self.carriers[-1] is not None:
            head = self.carriers[-1]
            self.workarounds.add('carrier-not-read-from-open-expected-type')
            return [cat('M := ', CORE_TYPES[head][0] if head in CORE_TYPES else self.hpath(head))]
        return []

    def do_items(self, seq):
        k = kind(seq)
        if k == 'Term.doSeqIndent':
            return [kids(it)[0] for it in kids(kids(seq)[0])]
        if k == 'Term.doSeqBracketed':
            return [kids(it)[0] for it in kids(kids(seq)[1])]
        self.todo(f'no rule for {k}', seq)

    def do_seq(self, seq):
        """A `do` sequence as Heather statements and the expression they end in."""
        items = self.do_items(seq)
        stmts = []
        for idx, el in enumerate(items):
            last = idx == len(items) - 1
            if last and kind(el) == 'Term.doNested':
                more, final = self.do_seq(kids(el)[1])
                return stmts + more, final
            pre, e = self.do_element(el, last)
            stmts += pre
            if last:
                return stmts, e
            stmts.append(e)
        self.todo('an empty do block', seq)

    def do_expr(self, seq):
        stmts, final = self.do_seq(seq)
        return E(self.block(stmts, final)) if stmts else final

    def do_block(self, seq):
        stmts, final = self.do_seq(seq)
        return self.block(stmts, final) if stmts else blk(final.doc)

    UNIT = E('Pointed::ret(trivial)')

    def do_element(self, el, last):
        """One element of a `do` sequence: the statements to run ahead of it, and the element
        itself, as the block's last expression or as a statement."""
        k = kind(el)
        pre = []
        if k == 'Term.doExpr':
            pre = self.hoist(kids(el)[0])
            e = self.term(kids(el)[0])
        elif k == 'Term.doReturn':
            if not last:
                self.todo('a `return` before the end of a do block', el)
            arg = kids(kids(el)[1])
            if not arg:
                e = E(call('Pointed::ret', ['trivial'] + self.carrier_arg()))
            else:
                pre = self.hoist(arg[0])
                e = E(call('Pointed::ret', [as_bool(self.term(arg[0])).doc] + self.carrier_arg()))
        elif k == 'Term.doLet':
            if last:
                self.todo('a do block that ends in a `let`', el)
            if kids(kids(el)[1]):
                self.todo('a `let mut`', el)
            decl = kids(kids(el)[3])[0]
            if kind(decl) == 'Term.letPatDecl' and self.tuple_parts(kids(decl)[0]) is not None:
                val = kids(decl)[-1]
                pre = self.hoist(val)
                stmts = self.tuple_stmts(kids(decl)[0], self.term(val).doc)
                return pre + stmts[:-1], stmts[-1]
            if kind(decl) != 'Term.letIdDecl':
                self.todo('a destructuring let', el)
            lid, binders, ty, _eq, val = kids(decl)
            if kids(binders):
                self.todo('a local function', el)
            name = local_name(kids(lid)[0]['i'])
            self.locals_in_decl.add(name)
            pre = self.hoist(val)
            return pre, self.let_stmt(name, ty, self.term(val), bound=kids(lid)[0])
        elif k == 'Term.doLetArrow':
            if last:
                self.todo('a do block that ends in a `let`', el)
            if kids(kids(el)[1]):
                self.todo('a `let mut`', el)
            decl = kids(el)[3]
            parts_of = None
            bound = None
            if kind(decl) == 'Term.doIdDecl':
                ident, ty, _arrow, rhs = kids(decl)
                name = local_name(ident['i'])
                bound = ident
            elif kind(decl) == 'Term.doPatDecl' and kind(kids(decl)[0]) == 'Term.hole' and not kids(kids(decl)[4]):
                ty, rhs = kids(decl)[1], kids(decl)[3]
                name = '_'
            elif kind(decl) == 'Term.doPatDecl' and not kids(kids(decl)[4]) and not kids(kids(decl)[1]) and \
                    self.tuple_parts(kids(decl)[0]) is not None:
                ty, rhs = kids(decl)[1], kids(decl)[3]
                name = None
                parts_of = kids(decl)[0]
            else:
                self.todo('a destructuring bind', el)
            if name is not None:
                self.locals_in_decl.add(name)
            if kind(rhs) == 'Term.doExpr':
                pre = self.hoist(kids(rhs)[0])
                if not kids(ty):
                    # bound with no type written: nothing is expected of the call's result
                    self.unparen(kids(rhs)[0])['_unexpected'] = True
                    self.actions.add(span(self.unparen(kids(rhs)[0])))
                value = self.term(kids(rhs)[0])
            elif kind(rhs) == 'Term.doIf':
                pre, value = self.do_if(kids(rhs)[1:])
                # an `if` is checked, never inferred: the bound name's type says what it gives
                value.branch = True
            else:
                self.todo(f'a bind of {kind(rhs)}', el)
            if parts_of is not None:
                if getattr(value, 'nested', False):
                    value = par(value, P_POST)
                stmts = self.tuple_stmts(parts_of, value.doc, ' <- ')
                return pre + stmts[:-1], stmts[-1]
            return pre, self.let_stmt(name, ty, value, arrow=' <- ', bound=bound)
        elif k == 'Term.doIf':
            pre, e = self.do_if(kids(el)[1:])
        elif k == 'Term.doUnless':
            _unless, condn, _do, seq = kids(el)
            pre = self.hoist(condn)
            e = E(group(cat('if ', self.term(condn).doc, ' ', blk(self.UNIT.doc), ' else ', self.do_block(seq))), P_LOW)
        elif k == 'Term.doMatch':
            discrs = [d for part in kids(el) if kind(part) == 'null' for d in kids(part) if kind(d) == 'Term.matchDiscr']
            scruts = []
            for discr in discrs:
                d = kids(discr)
                if kids(d[0]):
                    self.todo('a match that names its equation', el)
                pre += self.hoist(d[1])
                scruts.append(self.term(d[1]))
            alts = next(part for part in kids(el) if kind(part) == 'Term.matchAlts')
            e = self.match_build(scruts, self.match_rows(alts, self.do_expr), pre)
        elif k == 'Term.doNested':
            e = self.do_expr(kids(el)[1])
        else:
            self.todo(f'no rule for {k}', el)
        return pre, (e if last else cat(e.doc, ';'))

    def do_if(self, parts):
        """`if c then … else if … else …` of a do block, from the condition on."""
        prop, _then, seq, elifs, els = parts[0], parts[1], parts[2], kids(parts[3]), kids(parts[4])
        if kids(kids(prop)[0]):
            self.todo('an `if` that names its condition', prop)
        condn = kids(prop)[1]
        pre = self.hoist(condn)
        d = cat('if ', self.term(condn).doc, ' ', self.do_block(seq), ' else ')
        if elifs:
            # An `else if` is `[[else, if], condition, then, body]`.
            first = kids(elifs[0])
            rest_parts = [first[1], first[2], first[3], {'k': 'null', 'a': elifs[1:]}, parts[4]]
            inner_pre, inner = self.do_if(rest_parts)
            d = cat(d, self.block(inner_pre, inner) if inner_pre else inner.doc)
        elif els:
            d = cat(d, self.do_block(els[1]))
        else:
            d = cat(d, blk(self.UNIT.doc))
        return pre, E(group(d), P_LOW)

    def hoist(self, n):
        """Lean runs a nested action `(← e)` ahead of the statement it is in, wherever in the
        statement it stands. Heather's `(<- e)` does so too, but not from inside a branch of an
        `if` or `match` that is a term, and it is refused under a comparison. Such an action,
        and those that run before it, are bound by name ahead of the statement."""
        acts = []

        def walk(x, why):
            k = kind(x)
            if k is None or k in ('Term.do', 'Term.fun'):
                return
            if k == 'Term.nestedAction':
                walk(kids(x)[1], why)
                acts.append((x, why))
                return
            op = OPS.get(k)
            if op and op[0] in ('eq', 'cmp', 'prop'):
                why = why or 'comparison'
            if k == 'termIfThenElse':
                parts = kids(x)
                walk(parts[1], why)
                walk(parts[3], why or 'branch')
                walk(parts[5], why or 'branch')
                return
            for c in kids(x):
                walk(c, (why or 'branch') if k == 'Term.match' and kind(c) == 'Term.matchAlts' else why)
        walk(n, None)
        # an action whose call's implicit arguments name the value of an earlier one, which
        # Heather cannot see from inside the bind: that one is bound by name first
        # (Lean's position for an action takes its parentheses in; the node here does not)
        at = {(p + 1, e - 1): name for name, (p, e) in self.lift_at.items()}
        at.update({sp: name for name, sp in self.lift_at.items()})
        needed = set()
        for node, _ in acts:
            needed |= self.lifts_named(self.unparen(kids(kids(node)[1])[0]))
        if acts:
            # and where a term Lean found that is printed (a constructor's implicit field, a
            # `_`) names one
            lo, hi = span(n)
            text = ''.join(json.dumps(i['exX']) for sp, infos in self.infos.items()
                           if lo <= sp[0] and sp[1] <= hi for i in infos if i.get('exX') is not None
                           and (i['sk'].endswith('hole') or self.unwritten_fields(i['head'])))
            needed |= {m for m in self.lift_at if '"' + m + '"' in text}
        wanted = {sp for sp, name in at.items() if name in needed}
        acts = [(node, why or ('named' if span(node) in wanted else None)) for node, why in acts]
        last = max((i for i, (_, why) in enumerate(acts) if why), default=-1)
        pre = []
        for node, why in acts[:last + 1]:
            v = self.fresh_name()
            if span(node) in at:
                self.lift_names[at[span(node)]] = v
            self.actions.add(span(self.unparen(kids(kids(node)[1])[0])))
            pre.append(cat('let ' + v + ' <- ', self.term(kids(kids(node)[1])[0]).doc, ';'))
            node['_hoist'] = v
            if why == 'comparison':
                self.workarounds.add('nested-bind-refused-under-comparison')
        return pre

    def arg_nodes(self, argnode):
        return [a for a in kids(argnode) if kind(a) != 'Term.namedArgument']

    def loose_generics(self, c, argnodes):
        """The positions of the implicit parameters of `c`, types and values, that every
        argument whose parameter's type names one leaves open itself, as `invalid` does:
        nothing fixes them where the call is bound by `<-`."""
        if c is None:
            return []
        expl = [b for b in c['binders'] if b['bi'] == 'explicit']
        out = []
        for j, b in enumerate(c['binders']):
            if b['bi'] != 'implicit':
                continue
            naming = [k for k, q in enumerate(expl) if self.mentions(q.get('tyX'), b['n'])]
            if naming and all(k < len(argnodes) and self.open_generic(argnodes[k]) for k in naming):
                out.append(j)
        return out

    def open_generic(self, x):
        """Whether the term `x` is a call that leaves one of its type parameters open."""
        x = self.unparen(x)
        if kind(x) is None and 'i' in x:
            base, fields = self.ident_chain(x)
            if base[0] != 'const' or fields:
                return False
            c = self.const(base[1])
            return c is not None and not self.explicit(c) and self.leaves_open(c)
        if kind(x) == 'Term.app':
            cname, recv, _ = self.head_and_recv(kids(x)[0])
            c = self.const(cname) if cname else None
            if c is None or recv is not None:
                return False
            return self.leaves_open(c) or bool(self.loose_generics(c, self.arg_nodes(kids(x)[1])))
        return False

    def leaves_open(self, c):
        """Whether a call of `c` has an implicit parameter, a type or a value, that its result
        names and its explicit parameters' types do not."""
        return any(self.mentions(c.get('retX'), c['binders'][j]['n'])
                   for j in self.unfixed_generics(c) + self.unfixed_values(c))

    def lifts_named(self, x):
        """The nested actions whose values the implicit arguments of the call `x` name, where
        `x` is bound by `<-`: by Lean's names for them."""
        met = set()
        if kind(x) is None and 'i' in x:
            base, fields = self.ident_chain(x)
            if base[0] == 'const' and not fields and base[2] is not None:
                self.found_from_type(base[1], base[2], met)
        elif kind(x) == 'Term.app':
            cname, _, _ = self.head_and_recv(kids(x)[0])
            if cname is not None:
                self.found_from_type(cname, self.info(x), met)
        return met

    def t_Term_nestedAction(self, n):
        if '_hoist' in n:
            return E(n['_hoist'])
        inner = kids(n)[1]
        if kind(inner) == 'Term.doIf':
            # `(← if c then a else b)`: the `if` of a do block, whose branches are actions
            pre, branch = self.do_if(kids(inner)[1:])
            action = self.block(pre, branch) if pre else branch.doc
        else:
            self.actions.add(span(self.unparen(kids(inner)[0])))
            action = self.term(kids(inner)[0]).doc
        e = E(cat('<- ', action), P_LOW)
        e.nested = True
        e.action = action
        self.inline_binds += 1
        return e

    def t_Term_arrow(self, n):
        a, _, b = kids(n)
        return E(cat(par(self.prop(a), P_OR).doc, ' → ', self.prop(b).doc), P_LOW)

    def prop(self, n):
        """A term where Lean wants a proposition or a type: a Bool there is `b = true`."""
        e = self.term(n)
        i = self.info(self.unparen(n)) or self.info(n)
        if i is not None and i['tyHead'] == 'Bool':
            self.need('bool')
            return binop('=', par(e, P_CMP + 1), E('True'), P_CMP)
        return e

    def t_Term_depArrow(self, n):
        """`(a b : T) → U`: a function type that names its arguments."""
        binder, _, body = kids(n)
        d = self.prop(body).doc
        for name, how, tynode in reversed(self.binders([binder])):
            ty = self.term(tynode)
            lname = local_name(name)
            self.locals_in_decl.add(lname)
            d = cat(('(' if how == 'explicit' else '{') + lname + ': ', ty.doc, (')' if how == 'explicit' else '}'),
                    ' → ', d)
        return E(d, P_LOW)

    def t_Term_forall(self, n):
        """`∀ x y, P`: the function type from `x` and `y` to `P`, with the types Lean found."""
        parts = kids(n)
        body = parts[-1]
        tyspec = [p for p in parts[1:-1] if kind(p) == 'null' and kids(p) and kind(kids(p)[0]) == 'Term.typeSpec']
        binders = []
        for b in kids(parts[1]):
            if kind(b) is None and 'i' in b:
                if tyspec:
                    ty = self.term(kids(kids(tyspec[0])[0])[1])
                else:
                    bi = [i for i in self.infos.get(span(b), []) if i.get('binder')] or self.infos.get(span(b), [])
                    if not bi:
                        self.todo('a bound variable whose type the dump does not have', n)
                    ty = self.ty_expr(bi[0]['tyX'])
                binders.append(('explicit', local_name(b['i']), ty))
            elif kind(b) in ('Term.explicitBinder', 'Term.implicitBinder', 'Term.strictImplicitBinder'):
                for name, how, tynode in self.binders([b]):
                    binders.append((how, local_name(name), self.term(tynode)))
            else:
                self.todo(f'no rule for the binder {kind(b)} of a ∀', n)
        d = self.prop(body).doc
        for how, name, ty in reversed(binders):
            self.locals_in_decl.add(name)
            d = cat(('(' if how == 'explicit' else '{') + name + ': ', ty.doc, (')' if how == 'explicit' else '}'),
                    ' → ', d)
        return E(d, P_LOW)

    def t_exists(self, n):
        """`∃ x y, P`, with the types Lean found for `x` and `y`."""
        _ex, binders, _comma, body = kids(n)
        group_ = kids(binders)[0]
        if kind(group_) != 'Lean.unbracketedExplicitBinders' or kids(kids(group_)[1]):
            self.todo('an ∃ whose variables are given types', n)
        names = []
        for b in kids(kids(group_)[0]):
            ident = kids(b)[0]
            if 'i' not in ident:
                self.todo('an ∃ of an unnamed variable', n)
            bi = [i for i in self.infos.get(span(ident), []) if i.get('binder')] or self.infos.get(span(ident), [])
            if not bi:
                self.todo('a bound variable whose type the dump does not have', n)
            names.append((local_name(ident['i']), self.ty_expr(bi[0]['tyX'])))
        d = self.prop(body).doc
        for name, ty in reversed(names):
            self.locals_in_decl.add(name)
            d = cat('∃ ' + name + ': ', par(ty, P_OR).doc, ', ', d)
        return E(d, P_LOW)

    def t_Term_typeAscription(self, n):
        parts = kids(n)
        inner = parts[1]
        ty = [p for p in parts if kind(p) == 'null' and kids(p)]
        e = self.term(inner)
        if not ty:
            return e
        i = self.info(inner)
        if kind(inner) == 'num' and i is not None and i['tyW'] == 'BitVec':
            return e              # the numeral is already written at its width
        return E(cat('(', e.doc, ': ', self.term(kids(ty[0])[0]).doc, ')'))

    def t_Term_type(self, n):
        return E('Type')

    def t_Term_prop(self, n):
        return E('Type')

    # ------------------------------------------------------------ patterns

    def pat(self, n, ty=None):
        """A pattern. Lean records no type for a pattern that is not a name, so one written
        without its constructor, `⟨a, b⟩`, is read at `ty`, the type its place has, where the
        pattern around it gives that."""
        k = kind(n)
        if k is None and 'i' in n:
            base, fields = self.ident_chain(n)
            if base[0] == 'const' and not fields:
                c = self.const(base[1])
                if c and c['kind'] == 'ctor':
                    return self.ctor_pat(base[1], [])
            name = local_name(n['i'])
            self.locals_in_decl.add(name)
            return cat(name)
        if k == 'Term.hole':
            return cat('_')
        if k == 'Term.paren':
            return self.pat(kids(n)[1], ty)
        if k == 'Term.dotIdent':
            i = self.info(n)
            if i is None or i['head'].startswith('$'):
                self.todo('unresolved constructor pattern', n)
            return self.ctor_pat(i['head'], [])
        if k == 'Term.app':
            f, argnode = kids(n)
            cname, recv, _ = self.head_and_recv(f)
            if cname is None or recv is not None:
                self.todo('a pattern that is not a constructor', n)
            i = self.info(n)
            return self.ctor_pat(cname, [self.pat(a) for a in kids(argnode)], i.get('exX') if i else None)
        if k == 'Term.tuple':
            elems = kids(kids(n)[1])
            if not elems:
                return cat('_')           # `()`: the one value of its type
            items = [self.pat(elems[0])] + [self.pat(x) for x in kids(elems[2]) if 't' not in x]
            self.need('pair')
            d = items[-1]
            for it in reversed(items[:-1]):
                d = call('Pair', [it, d])
            return d
        if k == 'num':
            lit = kids(n)[0]['t']
            i = self.info(n)
            if lit == '0' and (i is None or i['tyHead'] == 'Nat'):
                return cat('Zero')
            self.todo('a numeric literal pattern', n)
        if k == '«term[_]»':
            elems = [x for x in kids(kids(n)[1]) if 't' not in x]
            self.need('list')
            d = cat('Nil')
            for x in reversed(elems):
                d = call('Cons', [self.pat(x), d])
            return d
        if k == '«term_::_»':
            self.need('list')
            elem = (ty or {}).get('a', [None])[0] if (ty or {}).get('c') == 'List' else None
            tail = self.unparen(kids(n)[2])
            if elem is None and kind(tail) is None and 'i' in tail:
                # the rest of the list is named, and Lean has that name's type
                ti = self.info(tail)
                tx = ti.get('tyX') if ti else None
                if tx and tx.get('c') == 'List' and tx.get('a'):
                    elem = tx['a'][0]
            return call('Cons', [self.pat(kids(n)[0], elem), self.pat(kids(n)[2], ty)])
        if k == 'Term.anonymousCtor':
            i = self.info(n)
            elems = [self.pat(x) for x in kids(kids(n)[1]) if 't' not in x]
            head = i['tyHead'] if i else (ty or n.get('_ty') or {}).get('c')
            if head == 'Prod':
                self.need('pair')
                d = elems[-1]
                for it in reversed(elems[:-1]):
                    d = call('Pair', [it, d])
                return d
            tc = self.const(head) if head else None
            if tc is not None and tc['kind'] == 'induct' and len(tc['ctors']) == 1:
                return call(self.type_name(head) if tc['isStruct'] else self.ctor_name(tc['ctors'][0]), elems)
            self.todo('an anonymous constructor pattern of an unknown type', n)
        self.todo(f'no pattern rule for {k}', n)

    # ------------------------------------------------------------ operators

    def unparen(self, n):
        while kind(n) == 'Term.paren':
            n = kids(n)[1]
        return n

    def operator(self, n, k, op):
        parts = kids(n)
        if op[0] == 'prefix':
            arg = self.prop(parts[1]) if op[1] == '¬' else self.term(parts[1])
            return E(cat(op[1], par(arg, P_PREFIX).doc), P_PREFIX)
        if op[0] == 'neg':
            i = self.info(n)
            if i is None or i['tyW'] not in ('Int', 'BitVec'):
                self.todo(f'a negation at {i["tyW"] if i else "an unknown type"}', n)
            if i and i['tyW'] == 'Int':
                self.need('int')
            return E(cat(par(self.term(parts[1]), P_POST).doc, '.neg()'))
        l, r = self.term(parts[0]), self.term(parts[2])
        i = self.info(n)
        res = i['tyW'] if i else None
        li = self.info(parts[0])
        lty = (li['tyW'] if li else None)
        form = op[0]
        if form == 'arith':
            sym, prec = op[1], op[2]
            if res == 'BitVec':
                self.need('x86::base::bits')
                if sym == '/':
                    return E(call('Bits::udiv', [l.doc, r.doc]))
            elif res == 'Int':
                self.need('int')
            elif res not in ('Nat',):
                self.todo(f'`{sym}` at {res}', n)
            return binop(sym, l, r, prec, right_assoc=(sym == '^'))
        if form == 'bits':
            sym, prec = op[1], op[2]
            if res != 'BitVec':
                self.todo(f'`{sym}` at {res}', n)
            self.need('x86::base::bits')
            return binop(sym, l, r, prec)
        if form == 'append':
            if res == 'BitVec':
                # Lean's `++` associates to the left and Heather's to the right. Where every
                # width is a literal the two readings are one word of one type, and the
                # chain is printed as the source has it; elsewhere the source's nesting is kept.
                self.need('x86::base::bits')
                if kind(parts[0]) == k and i is not None and CLOSED_WIDTH.fullmatch(i['ty']):
                    return E(cat(l.doc, ' ++', nest(cat(group(LINE), par(r, P_ADD + 1).doc))), P_APPEND)
                return append_op(l, r)
            if res in ('List', 'String'):
                return append_op(l, r)
            self.todo(f'`++` at {res}', n)
        if form == 'bool':
            return binop(op[1], l, r, op[2])
        if form == 'eq':
            if li is not None and li['tyHead'] == '$fvar':
                self.workarounds.add('equality-test-at-deceq-type-variable')
                e = E(call(local_name(li['ty']) + '.eq_bit', [l.doc, r.doc]))
                return e if op[1] == '==' else E(cat('!', e.doc), P_PREFIX)
            if OPS.get(kind(self.unparen(parts[0])), ('',))[0] in ('eq', 'cmp') and \
                    OPS.get(kind(self.unparen(parts[2])), ('',))[0] in ('eq', 'cmp'):
                self.workarounds.add('comparison-of-comparisons-not-read-as-bool')
                l = E(cat('(', l.doc, ': Bool)'))
            return binop(op[1], par(l, P_CMP + 1), r, P_CMP, cmp=True)
        if form == 'cmp':
            sym, flip = op[1], op[2]
            if lty == 'BitVec':
                self.need('x86::base::bits')
            elif lty == 'Int':
                self.need('int')
            elif lty != 'Nat':
                self.todo(f'`{sym}` at {lty}', n)
            a, b = (r, l) if flip else (l, r)
            return binop(sym, par(a, P_CMP + 1), b, P_CMP, cmp=(i is not None and i['tyHead'] == 'Bool'))
        if form == 'prop':
            if op[2] == P_CMP:
                return binop(op[1], par(l, P_CMP + 1), r, P_CMP)
            return binop(op[1], self.prop(parts[0]), self.prop(parts[2]), op[2])
        if form == 'pair_type':
            self.need('pair')
            return E(cat('Pair<', l.doc, ', ', r.doc, '>'))
        if form == 'cons':
            self.need('list')
            return E(call('Cons', [l.doc, r.doc]))
        self.todo(f'no rule for operator {k}', n)

    # ------------------------------------------------------------ declarations

    def binders(self, nodes):
        """Binder syntax as (name, how, type node) triples."""
        out = []
        for b in nodes:
            k = kind(b)
            if k in ('Term.explicitBinder', 'Term.implicitBinder', 'Term.strictImplicitBinder'):
                idents = kids(kids(b)[1])
                ty = kids(kids(b)[2])
                tynode = ty[1] if ty else None
                if k == 'Term.explicitBinder' and kids(kids(b)[3]):
                    self.todo('a binder with a default value', b)
                for ident in idents:
                    out.append((ident['i'] if 'i' in ident else '_',
                                'explicit' if k == 'Term.explicitBinder' else 'implicit', tynode))
            elif k == 'Term.instBinder':
                inner = kids(b)[2]
                out.append((None, 'inst', inner))
            else:
                self.todo(f'no rule for binder {k}', b)
        return out

    def is_sort(self, tynode):
        return kind(tynode) in ('Term.type', 'Term.sort', 'Term.prop')

    def signature(self, cname, binders, owner_self=True):
        """Generic parameters and value parameters of a declaration."""
        generics, bounds, params = [], {}, []
        owner = cname.rsplit('.', 1)[0] if '.' in cname else None
        oc = self.const(owner) if owner else None
        self_done = not (owner_self and oc is not None and oc['kind'] == 'induct')
        for name, how, tynode in binders:
            if how == 'inst':
                cls = self.info(tynode)
                head = cls['head'] if cls else None
                tk = kind(tynode)
                arg = kids(kids(tynode)[1])[0] if tk == 'Term.app' else None
                if head == 'DecidableEq' and arg is not None and 'i' in arg:
                    bounds[local_name(arg['i'])] = 'DecEq'
                    continue
                if head == 'Hashable':
                    continue          # only the Lean compiler asks for it
                self.todo(f'no rule for an instance of {head}', tynode)
            lname = local_name(name)
            self.locals_in_decl.add(lname)
            if self.is_sort(tynode):
                if how == 'implicit' or not owner_self:
                    # a type's own `(π : Type)` is a type parameter here, as its uses write it
                    generics.append(lname)
                else:
                    params.append(cat(lname + ': Type'))
                continue
            ty = self.term(tynode)
            if how == 'implicit':
                params.append(cat('{' + lname + ': ', ty.doc, '}'))
                continue
            is_self = False
            if not self_done:
                ti = self.info(tynode)
                head = None
                if kind(tynode) == 'Term.app':
                    ti = self.info(kids(tynode)[0])
                if ti is not None:
                    head = ti['head']
                if head == owner:
                    is_self = True
                    self_done = True
            params.append(cat(('self ' if is_self else '') + lname + ': ', ty.doc))
        gdocs = [g + (': ' + bounds[g] if g in bounds else '') for g in generics]
        return gdocs, params

    def variable_binders(self, cname, own, retnode=None):
        """The binders a `variable` command gave this declaration. A name the declaration
        binds itself, before its colon or in the Π its type begins with (`readReg : {sz : Size}
        → Reg sz → …` under `variable {sz : Size}`), is a variable's only if Lean's constant has
        it once more."""
        c = self.const(cname)
        if c is None:
            return []
        left = {}
        for b in c['binders']:
            left[b['n']] = left.get(b['n'], 0) + 1
        bound = [n for n, _, _ in own]
        t = retnode
        while kind(t) == 'Term.depArrow':
            bound += [n for n, _, _ in self.binders([kids(t)[0]])]
            t = kids(t)[2]
        for n in bound:
            if n in left:
                left[n] -= 1
        # Lean gives a declaration an instance variable only if it is used
        insts = any(b['bi'] == 'inst' for b in c['binders'])
        out = []
        for name, how, tynode in self.variables:
            if name is not None and left.get(name, 0) > 0:
                out.append((name, how, tynode))
            elif name is None and insts:
                out.append((name, how, tynode))
        return out

    def doc_comment(self, mods):
        docs = kids(kids(mods)[0]) if kids(mods) else []
        for d in docs:
            if kind(d) == 'Command.docComment':
                body = kids(d)[1]['t']
                body = body[:-2] if body.endswith('-/') else body
                lines = [l.strip() for l in body.strip().split('\n')]
                return [T('/// ' + l if l else '///') for l in lines]
        return []

    def with_docs(self, docs, d):
        out = []
        for x in docs:
            out += [x, HARD]
        return cat(*out, d)

    def deriving(self, node, tname, cname):
        out = []
        classes = [self.text(c).strip() for c in kids(node) for c in kids(c) if kind(c) == 'null' for c in kids(c)
                   if kind(c) == 'Command.derivingClass']
        if any(c in ('DecidableEq', 'BEq') for c in classes):
            self.need('derive')
            self.need('bool')
            tc = self.const(cname)
            for ctor in (tc['ctors'] if tc else []):
                cc = self.const(ctor)
                if cc and any('Option' in b['ty'] or '×' in b['ty'] for b in cc['binders']):
                    self.need('option_pair_eq')
            sorts = [local_name(b['n']) for b in (tc['binders'] if tc else []) if b['tyHead'] == '$sort']
            if sorts:
                lam = ' '.join(f'({g}: Type)' for g in sorts)
                out.append(cat(f'generate decidable_eq(λ {lam} => {tname}<{", ".join(sorts)}>);'))
            else:
                out.append(cat('generate decidable_eq(' + tname + ');'))
        for c in classes:
            if c not in ('DecidableEq', 'BEq', 'Repr', 'Hashable', 'Inhabited'):
                self.todos.append(f'deriving {c} dropped')
        return out

    def d_structure(self, mods, body):
        cname = self.declared_name(body)
        parts = kids(body)
        tname = self.hpath(cname)
        sig = next(p for p in parts if kind(p) == 'Command.optDeclSig')
        own = self.binders(kids(kids(sig)[0]))
        ext = next((p for p in parts if kind(p) == 'null' and any(kind(x) == 'Command.extends' for x in kids(p))), None)
        parents = []
        if ext is not None:
            for sp in atoms_nodes(ext, 'Command.structParent'):
                # `extends user : UserRegs` names the part; Heather reaches it as `r.UserRegs()`
                parents.append(self.term(kids(sp)[1]).doc)
        generics, params = self.signature(cname, self.variable_binders(cname, own) + own, owner_self=False)
        fields = []
        fnode = None
        for p in parts:
            for x in atoms_nodes(p, 'Command.structFields'):
                fnode = x
        if fnode is not None:
            for f in kids(kids(fnode)[0]):
                fk = kind(f)
                if fk == 'Command.structSimpleBinder':
                    fmods, ident, fsig = kids(f)[0], kids(f)[1], kids(f)[2]
                    ty = kids(kids(fsig)[1])[0]
                    names = [ident['i']]
                    tynode = kids(ty)[1]
                    default = kids(f)[3]
                elif fk == 'Command.structExplicitBinder':
                    fmods = kids(f)[0]
                    names = [x['i'] for x in kids(kids(f)[2])]
                    fsig = kids(f)[3]
                    ty = kids(kids(fsig)[1])[0]
                    tynode = kids(ty)[1]
                    default = kids(f)[4]
                else:
                    self.todo(f'no rule for field {fk}', f)
                if kids(default):
                    self.todo('a field with a default value', f)
                docs = self.doc_comment(fmods)
                tydoc = self.term(tynode).doc
                for nm in names:
                    fields.append((docs, cat(local_name(nm) + ': ', tydoc)))
        head = cat('record ' + tname)
        if generics:
            head = cat(head, '<' + ', '.join(generics) + '>')
        if params:
            head = cat(head, '(', nest(fill(params)), ')')
        if parents:
            head = cat(head, ' extends ', fill(parents))
        if cname in getattr(self, 'member_types', ()):
            self.workarounds.add('nested-type-has-no-members')
        elif cname in getattr(self, 'renamed_types', ()):
            self.workarounds.add('type-under-owner-declared-later')
        d = self.braced_list(head, fields) if fields else cat(head, ' {}')
        out = [self.with_docs(self.doc_comment(mods), d)]
        der = next((p for p in parts if kind(p) == 'Command.optDeriving'), None)
        if der is not None:
            out += self.deriving(der, tname, cname)
        return out

    def braced_list(self, head, items):
        """Fields or constructors: on one line if they fit and none has a
        comment, else one to a line."""
        if any(d for d, _ in items):
            parts = []
            for i, (d, f) in enumerate(items):
                parts += [HARD] if i else []
                parts.append(self.with_docs(d, cat(f, ',')))
            return cat(head, ' ', blk(cat(*parts)))
        flat = cat(head, ' { ', fill([f for _, f in items]), ' }')
        if len(render(flat, 10 ** 6)) <= WIDTH:
            return cat(T(render(flat, 10 ** 6)))
        parts = []
        for i, (d, f) in enumerate(items):
            parts += [HARD] if i else []
            parts.append(cat(f, ','))
        return cat(head, ' ', blk(cat(*parts)))

    def d_inductive(self, mods, body):
        cname = self.declared_name(body)
        parts = kids(body)
        tname = self.hpath(cname)
        if cname in getattr(self, 'renamed_types', ()):
            self.workarounds.add('inductive-not-declarable-under-owner-path')
        c = self.const(cname)
        if c['nindices']:
            return self.relation(mods, body, cname, c, parts, tname)
        sig = next(p for p in parts if kind(p) == 'Command.optDeclSig')
        own = self.binders(kids(kids(sig)[0]))
        generics, params = self.unbound(*self.signature(cname, self.variable_binders(cname, own) + own,
                                                        owner_self=False))
        ctors = []
        for p in parts:
            if kind(p) != 'null':
                continue
            for ct in kids(p):
                if kind(ct) != 'Command.ctor':
                    continue
                cdoc, _bar, cmods, ident, csig = kids(ct)
                docs = self.doc_comment(ct) or self.doc_comment(cmods)
                full = cname + '.' + ident['i']
                name = self.names[full]
                bs = self.binders(kids(kids(csig)[0]))
                if kids(kids(csig)[1]):
                    self.todo('a constructor with a written type', ct)
                fields = []
                for bname, how, tynode in bs:
                    if how == 'inst' or (how != 'explicit' and bname in (None, '_')):
                        self.todo('an implicit constructor field without a name', ct)
                    fields.append(cat(local_name(bname) + ': ', self.term(tynode).doc))
                ctors.append((docs, call(name, fields) if fields else cat(name)))
        if cname in self.clashing:
            self.workarounds.add(self.clashing[cname])
        head = cat('inductive ' + tname)
        if generics:
            head = cat(head, '<' + ', '.join(generics) + '>')
        if params:
            head = cat(head, '(', nest(fill(params)), ')')
        d = self.braced_list(head, ctors)
        out = [self.with_docs(self.doc_comment(mods), d)]
        der = next((p for p in parts if kind(p) == 'Command.optDeriving'), None)
        if der is not None:
            out += self.deriving(der, tname, cname)
        return out

    def unbound(self, generics, params):
        """An inductive type cannot bound a type parameter: the equality test of each bounded
        one is the type's first value parameter instead (`DecEq::of()` at a use)."""
        plain, tests = [], []
        for g in generics:
            if g.endswith(': DecEq'):
                g = g[:-len(': DecEq')]
                tests.append(cat(('deq' if not tests else 'deq' + g) + ': DecEq<' + g + '>'))
                self.workarounds.add('inductive-type-parameter-bounds')
                self.need('bool')
            plain.append(g)
        return plain, tests + params

    def index_base(self, tynode):
        """A name for an index the source left unnamed: its type's, without the capital."""
        node = self.unparen(tynode)
        head = None
        if kind(node) == 'Term.app':
            hi = self.info(kids(node)[0])
            head = hi['head'] if hi else None
            if head in ('Option', 'List'):
                return self.index_base(kids(kids(node)[1])[0])
            if head is None or head.startswith('$'):
                head = self.text(kids(node)[0]).strip()
        else:
            hi = self.info(node)
            head = hi['head'] if hi else None
            if head is None or head.startswith('$'):
                head = self.text(node).strip()
        short = plain_name(head.rsplit('.', 1)[-1])
        return local_name(short[0].lower() + short[1:])

    def family(self, mods, cname, own, dom, ctor_nodes, tname):
        """A type of data with one index, written as Heather writes a family: the head names
        the index, and each constructor says which index it is at. A constructor's implicit
        arguments are fields."""
        allb = self.variable_binders(cname, own) + own
        generics, params = self.unbound(*self.signature(cname, allb, owner_self=False))
        taken = {local_name(n) for n, _, _ in allb if n}
        rows = []
        for ct in ctor_nodes:
            cdoc, _bar, cmods, ident, csig = kids(ct)
            bs = self.binders(kids(kids(csig)[0]))
            tspec = kids(kids(csig)[1])
            if not tspec:
                self.todo('a constructor of an indexed family without its type', ct)
            rt = kids(tspec[0])[1]
            while kind(rt) == 'Term.depArrow':
                bs += self.binders([kids(rt)[0]])
                rt = kids(rt)[2]
            for bname, how, _ in bs:
                if how == 'inst' or bname in (None, '_'):
                    self.todo('a constructor field without a name', ct)
                taken.add(local_name(bname))
            rows.append((ct, cmods, ident, bs, rt))
        name, tynode = dom
        if name not in (None, '_'):
            idx = local_name(name)
        else:
            base = self.index_base(tynode)
            idx, k = base, 1
            while idx in taken:
                k += 1
                idx = base + str(k)
        ctors = []
        for ct, cmods, ident, bs, rt in rows:
            docs = self.doc_comment(ct) or self.doc_comment(cmods)
            fields = []
            for bname, _, bty in bs:
                self.locals_in_decl.add(local_name(bname))
                fields.append(cat(local_name(bname) + ': ', self.prop(bty).doc))
            cn = self.names[cname + '.' + ident['i']]
            ctors.append((docs, cat(call(cn, fields) if fields else cn, ': ', self.prop(rt).doc)))
        if cname in self.clashing:
            self.workarounds.add(self.clashing[cname])
        head = cat('inductive ' + tname)
        if generics:
            head = cat(head, '<' + ', '.join(generics) + '>')
        if params:
            head = cat(head, '(', nest(fill(params)), ')')
        head = cat(head, ': (' + idx + ': ', self.prop(tynode).doc, ') → Type')
        return [self.with_docs(self.doc_comment(mods), self.braced_list(head, ctors))]

    def relation(self, mods, body, cname, c, parts, tname):
        """An inductive relation with indices. A family here has one index, so the indices are
        parameters and each constructor ends with an equation per index (README, departure D8).
        An index whose type depends on the index before it shares an equation with it, between
        dependent pairs."""
        self.workarounds.add('indexed-families')
        if c.get('isRec'):
            self.todo('a recursive indexed family', body)
        sig = next(p for p in parts if kind(p) == 'Command.optDeclSig')
        own = self.binders(kids(kids(sig)[0]))
        spec = kids(kids(sig)[1])
        t = kids(spec[0])[1]
        doms = []
        while kind(t) in ('Term.arrow', 'Term.depArrow'):
            if kind(t) == 'Term.arrow':
                doms.append((None, kids(t)[0]))
            else:
                for name, how, tynode in self.binders([kids(t)[0]]):
                    doms.append((name, tynode))
            t = kids(t)[2]
        ctor_nodes = [ct for p in parts if kind(p) == 'null' for ct in kids(p) if kind(ct) == 'Command.ctor']
        if kind(t) != 'Term.prop' and len(doms) == 1 and c['nindices'] == 1:
            self.workarounds.discard('indexed-families')
            return self.family(mods, cname, own, doms[0], ctor_nodes, tname)
        if kind(t) != 'Term.prop' or len(doms) != c['nindices']:
            self.todo('an indexed family of data', body)
        allb = self.variable_binders(cname, own) + own
        generics, params = self.unbound(*self.signature(cname, allb, owner_self=False))
        taken = {local_name(n) for n, _, _ in allb if n}
        for ct in ctor_nodes:
            for bname, _, _ in self.binders(kids(kids(kids(ct)[4])[0])):
                if bname:
                    taken.add(local_name(bname))
        names = []
        for name, tynode in doms:
            if name not in (None, '_'):
                nm = local_name(name)
                if nm in taken:
                    self.todo('an index with the name of a parameter or a field', body)
            else:
                base = self.index_base(tynode)
                nm, k = base, 1
                while nm in taken:
                    k += 1
                    nm = base + str(k)
            taken.add(nm)
            self.locals_in_decl.add(nm)
            names.append(nm)
        # an index whose type names an earlier index is paired with it
        partner = {}
        for j, (_, tynode) in enumerate(doms):
            roots = {a['i'].split('.')[0] for a in atoms(tynode) if 'i' in a}
            deps = [i for i in range(j) if doms[i][0] not in (None, '_') and doms[i][0] in roots]
            if deps:
                if len(deps) > 1 or deps[0] != j - 1 or deps[0] in partner or deps[0] in partner.values():
                    self.todo('an index that depends on more than the index before it', body)
                partner[j] = deps[0]
        tys = [self.term(tynode) for _, tynode in doms]
        for nm, ty in zip(names, tys):
            params.append(cat(nm + ': ', ty.doc))
        ctors = []
        for ct in ctor_nodes:
            cdoc, _bar, cmods, ident, csig = kids(ct)
            docs = self.doc_comment(ct) or self.doc_comment(cmods)
            full = cname + '.' + ident['i']
            bs = self.binders(kids(kids(csig)[0]))
            tspec = kids(kids(csig)[1])
            if not tspec:
                self.todo('a constructor of an indexed family without its type', ct)
            rt = kids(tspec[0])[1]
            while kind(rt) == 'Term.depArrow':
                bs += self.binders([kids(rt)[0]])
                rt = kids(rt)[2]
            if kind(rt) != 'Term.app':
                self.todo('a constructor of an indexed family whose type is not the family applied', ct)
            args = [a for a in kids(kids(rt)[1]) if kind(a) != 'Term.namedArgument']
            if len(args) < len(doms):
                self.todo('a constructor that gives fewer indices than the family has', ct)
            cc = self.const(full)
            if cc is not None and cc['nfields'] != len(bs):
                self.todo('a constructor with a field the source does not write', ct)
            fields = []
            for bname, how, tynode in bs:
                if how == 'inst' or bname in (None, '_'):
                    self.todo('a constructor field without a name', ct)
                self.locals_in_decl.add(local_name(bname))
                fields.append(cat(local_name(bname) + ': ', self.prop(tynode).doc))
            given = args[len(args) - len(doms):]
            for j, arg in enumerate(given):
                if j in partner.values():
                    continue
                rhs = as_bool(self.term(arg))
                if j in partner:
                    i = partner[j]
                    self.need('logic')
                    first = as_bool(self.term(given[i]))
                    fam = cat('Exists<', tys[i].doc, '>(λ ' + names[i] + ' => ', tys[j].doc, ')')
                    lhs = cat('(Exists(' + names[i] + ', ' + names[j] + '): ', fam, ')')
                    eq = cat(lhs, ' = ', call('Exists', [first.doc, rhs.doc]))
                    fields.append(cat(names[i] + '_' + names[j] + '_is: ', eq))
                else:
                    fields.append(cat(names[j] + '_is: ', names[j] + ' = ', par(rhs, P_CMP + 1).doc))
            ctors.append((docs, call(self.names[full], fields)))
        if cname in self.clashing:
            self.workarounds.add(self.clashing[cname])
        if cname in getattr(self, 'renamed_types', ()):
            self.workarounds.add('inductive-not-declarable-under-owner-path')
        head = cat('inductive ' + tname)
        if generics:
            head = cat(head, '<' + ', '.join(generics) + '>')
        head = cat(head, '(', nest(fill(params)), ')')
        d = self.braced_list(head, ctors)
        return [self.with_docs(self.doc_comment(mods), d)]

    def large(self, node):
        """Whether a type mentions `Prop`, itself or through a name that does. `Prop` is `Type`
        here, so such a type is one universe up, and an alias for it has to say so."""
        if node is None:
            return False
        if kind(node) == 'Term.prop':
            return True
        if 'k' in node:
            return any(self.large(c) for c in kids(node))
        if 'i' in node:
            i = self.info(node)
            return i is not None and self.names.get('large:' + i['head']) is not None
        return False

    def d_definition(self, mods, body):
        cname = self.declared_name(body)
        parts = kids(body)
        sig = next(p for p in parts if kind(p) in ('Command.optDeclSig', 'Command.declSig'))
        own = self.binders(kids(kids(sig)[0]))
        tyspec = kids(sig)[1]
        if kind(tyspec) == 'null':
            tyspec = kids(tyspec)[0] if kids(tyspec) else None
        retnode = kids(tyspec)[1] if tyspec is not None else None
        val = next(p for p in parts if kind(p) in ('Command.declValSimple', 'Command.declValEqns'))
        allb = self.variable_binders(cname, own, retnode) + own
        path = self.hpath(cname)
        c = self.const(cname)
        owner_c = self.const(cname.rsplit('.', 1)[0]) if '.' in cname else None
        if self.is_alias(owner_c) and cname.rsplit('.', 1)[0] != 'X86.Bits':
            self.workarounds.add('alias-members-not-dot-callable')
        if kind(val) == 'Command.declValEqns':
            return self.equations(mods, cname, path, allb, retnode, val)
        if kids(val)[3:] and kids(kids(val)[3]):
            self.todo('a definition with `where` declarations', body)
        term = kids(val)[1]
        generics, params = self.signature(cname, allb)
        docs = self.doc_comment(mods)
        if retnode is None:
            if c is None:
                self.todo('a definition without a written type', body)
            ret = self.ty_expr(c['retX'])
        else:
            ret = self.term(retnode)
        sort = kind(retnode) == 'Term.type' if retnode is not None else (c is not None and c['retHead'] == '$sort')
        if sort and self.large(term):
            self.names['large:' + cname] = 'Type<1>'
            ret = E('Type<1>')
        if not params and not generics:
            if kind(term) == 'Term.do':
                value = E(self.block(*self.do_seq(kids(term)[1])))
            else:
                value = self.term(term)
            d = group(cat('def ' + path + ': ', ret.doc, ' =', nest(cat(LINE, value.doc)), ';'))
            return [self.with_docs(docs, d)]
        return [self.with_docs(docs, self.fn_doc(path, generics, params, ret, term))]

    def fn_doc(self, path, generics, params, ret, term):
        head = cat('fn ' + path)
        if generics:
            head = cat(head, '<' + ', '.join(generics) + '>')
        head = cat(head, '(', nest(fill(params)), ') → ', ret.doc, ' ')
        if kind(term) == 'Term.let':
            stmts, final = self.let_chain(term)
            return cat(head, self.block(stmts, final))
        if kind(term) == 'Term.do':
            stmts, final = self.do_seq(kids(term)[1])
            if stmts:
                return cat(head, self.block(stmts, final))
            term = final
        value = self.term(term) if not isinstance(term, E) else term
        return group(cat(head, blk(value.doc)))

    def equations(self, mods, cname, path, allb, retnode, val):
        """`def f : A → B → C | p, q => e | ...`: a function of the arguments matched. An
        argument that the written type hides behind a name (`def f (p : Profile) : Profile | d =>
        e`, where `Profile` is a function type) is the argument of a λ."""
        alts_node = kids(kids(val)[0])[0]
        generics, params = self.signature(cname, allb)
        rows = self.match_rows(alts_node, self.term)
        npats = len(rows[0][0])
        doms, hows = [], []
        t = retnode
        while len(doms) < npats and kind(t) in ('Term.arrow', 'Term.depArrow'):
            if kind(t) == 'Term.arrow':
                doms.append((None, kids(t)[0]))
                hows.append('explicit')
            else:
                for name, how, tynode in self.binders([kids(t)[0]]):
                    doms.append((name, tynode))
                    hows.append(how)
            t = kids(t)[2]
        if len(doms) > npats:
            self.todo('equations that match fewer arguments than a binder names', val)
        owner = cname.rsplit('.', 1)[0] if '.' in cname else None
        oc = self.const(owner) if owner else None
        taken = {render(q, 10 ** 6).split(':')[0].replace('self ', '').strip('{') for q in params}
        names = []
        lam = []
        for j in range(npats):
            col = [ps[j] for ps, _ in rows]
            used = {local_name(self.unparen(q)['i']) for q in col if self.is_var(q)}
            bname, dom = doms[j] if j < len(doms) else (None, None)
            if dom is not None:
                di = self.info(kids(dom)[0] if kind(dom) == 'Term.app' else dom)
                head = di['head'] if di else None
            else:
                infos = [self.info(self.unparen(q)) for q in col]
                head = next((i['tyHead'] for i in infos if i is not None), None)
            if bname is not None and bname != '_':
                name = local_name(bname)
            elif len(used) == 1 and not (used & taken):
                name = next(iter(used))
            else:
                base = PARAM_NAMES.get(head)
                if base is None:
                    short = (head or 'x').rsplit('.', 1)[-1]
                    base = short[0].lower() + short[1:]
                name, k = base, 1
                while name in taken or name in self.locals_in_decl:
                    k += 1
                    name = base + str(k)
            taken.add(name)
            self.locals_in_decl.add(name)
            names.append(name)
            if dom is None:
                lam.append(name)
                continue
            if hows[j] == 'implicit':
                # `{sz : Size} → Reg sz → …` matched as `| sz, .low g`: still an implicit
                params.append(cat('{' + name + ': ', self.term(dom).doc, '}'))
                continue
            is_self = oc is not None and oc['kind'] == 'induct' and head == owner and \
                not any('self ' in render(q, 10 ** 6) for q in params)
            params.append(cat(('self ' if is_self else '') + name + ': ', self.term(dom).doc))
        if self.rec_arg is not None and self.rec_name is None and self.const(cname):
            nb = len(self.const(cname)['binders'])
            extra, u = 0, t
            while kind(u) in ('Term.arrow', 'Term.depArrow'):
                extra += 1 if kind(u) == 'Term.arrow' else len(self.binders([kids(u)[0]]))
                u = kids(u)[2]
            first = nb - extra - npats
            if first <= self.rec_arg < first + npats:
                self.rec_name = names[self.rec_arg - first]
        ret = self.prop(t)
        # An argument every row only names, whose type mentions an implicit argument matched
        # alongside (`{sz : Size} → Reg sz → Bits sz.bits → …`, `| sz, .low g, v`): Lean refines
        # its type in each row with the index, and Heather's match refines only the result. So
        # each arm takes it as a function of it, and the match is applied to it.
        implicit_cols = {names[j] for j in range(min(len(hows), npats)) if hows[j] == 'implicit'}
        convoy = []
        for j in range(npats):
            if j >= len(doms) or hows[j] == 'implicit' or not implicit_cols:
                continue
            col = [ps[j] for ps, _ in rows]
            if not all(self.is_var(q) or self.is_hole(q) for q in col):
                continue
            mentions = {local_name(a['i'].split('.')[0]) for a in atoms(doms[j][1]) if 'i' in a}
            if mentions & implicit_cols:
                convoy.append(j)
        if convoy and any(not all(self.is_var(ps[j]) or self.is_hole(ps[j]) for ps, _ in rows)
                          for j in range(npats) if j not in convoy and hows[j] != 'implicit'):
            self.workarounds.add('indexed-match-leaves-index-typed-locals')
            new_rows = []
            for ps, rhs in rows:
                bound = [local_name(self.unparen(ps[j])['i']) if self.is_var(ps[j]) else names[j] for j in convoy]
                hole = {'k': 'Lean.Parser.Term.hole', 'a': [{'t': '_'}]}
                ps = [hole if j in convoy else q for j, q in enumerate(ps)]
                carried = E(cat('λ ' + ' '.join(bound) + ' => ', rhs.doc), P_LOW)
                carried.hyg = getattr(rhs, 'hyg', set())
                new_rows.append((ps, carried))
            rows = new_rows
        else:
            convoy = []
        scruts = [E(x) for x in names]
        for j, sc in enumerate(scruts):
            # a type that names an earlier argument: enough for `dependent` to see
            dom = doms[j][1] if j < len(doms) else None
            roots = {a['i'].split('.')[0] for a in atoms(dom) if 'i' in a} if dom is not None else set()
            sc.ty = {'a': [{'v': local_name(r)} for r in roots]}
        body = self.match_build(scruts, rows)
        if convoy:
            k = 'go' if 'go' not in self.locals_in_decl else self.fresh_name()
            self.locals_in_decl.add(k)
            fty = cat(*[cat(par(self.term(doms[j][1]), P_ADD).doc, ' → ') for j in convoy], ret.doc)
            body = E(cat('let ' + k + ': ', fty, ' = ', body.doc, ';', HARD,
                         call(k, [E(names[j]) for j in convoy])))
        if lam:
            body = E(cat('λ ' + ' '.join(lam) + ' => ', body.doc), P_LOW)
        docs = self.doc_comment(mods)
        if not params and not generics:
            d = group(cat('def ' + path + ': ', ret.doc, ' =', nest(cat(LINE, body.doc)), ';'))
            return [self.with_docs(docs, d)]
        head = cat('fn ' + path)
        if generics:
            head = cat(head, '<' + ', '.join(generics) + '>')
        d = cat(head, '(', nest(fill(params)), ') → ', ret.doc, ' ', blk(body.doc))
        return [self.with_docs(docs, d)]

    def pattern_names(self, alts_node):
        return {a['i'] for a in atoms(alts_node) if 'i' in a}

    def d_abbrev(self, mods, body):
        return self.d_definition(mods, body)

    def d_instance(self, mods, body):
        """`instance : Monad M where pure … bind …`: Heather's two classes, `Pointed` and `Bind`."""
        sig = next(q for q in kids(body) if kind(q) == 'Command.declSig')
        ty = kids(kids(sig)[1])[1]
        cls = self.info(kids(ty)[0]) if kind(ty) == 'Term.app' else None
        head = cls['head'] if cls else None
        if head == 'Hashable':
            return []                 # only the Lean compiler asks for it
        if head != 'Monad' or kids(kids(sig)[0]):
            self.todo(f'no rule for an instance of {head}', body)
        carrier = self.term(kids(kids(ty)[1])[0])
        where = next((q for q in kids(body) if kind(q) == 'Command.whereStructInst'), None)
        if where is None:
            self.todo('an instance not given by `where`', body)
        fields = {}
        for f in atoms_nodes(where, 'Term.structInstField'):
            name = kids(kids(f)[0])[0]['i']
            rest = kids(kids(f)[1])
            binders = [b['i'] for b in kids(rest[0]) if 'i' in b]
            fields[name] = (binders, kids(rest[2])[2])
        if set(fields) != {'pure', 'bind'}:
            self.todo('a Monad instance that gives other than `pure` and `bind`', body)
        out = []
        for cls_name, field, implicit, arity in (('Bind', 'bind', '{A} {B} ', 2), ('Pointed', 'pure', '{A} ', 1)):
            binders, valnode = fields[field]
            for b in binders:
                self.locals_in_decl.add(local_name(b))
            names = [local_name(b) for b in binders]
            value = self.term(valnode)
            target, _, _ = self.head_and_recv(valnode) if not names and kind(valnode) in (None, 'Term.dotIdent') \
                else (None, None, None)
            tc = self.const(target) if target else None
            if tc is not None and tc['kind'] == 'ctor':
                names = ['a', 'f'][:arity] if arity == 1 else ['m', 'f']
                value = self.emit_call(target, None, [E(v) for v in names], [])
            if names:
                value = E(cat('λ ' + implicit + ' '.join(names) + ' => ', value.doc), P_LOW)
            out.append(group(cat('instance ' + cls_name + '<', carrier.doc, '> ', blk(cat(field + ' := ', value.doc)))))
        docs = self.doc_comment(mods)
        return [self.with_docs(docs, out[0])] + out[1:]

    # ------------------------------------------------------------ module

    def mentions_self(self, body):
        """Whether the declaration at hand names itself: Lean recorded a structural recursion
        for it, or its body names it where Lean elaborated a local for it (`$fvar`, or `$mdata`
        around a recursive call)."""
        d = self.declaring
        if not d:
            return False
        dc = self.const(d)
        if dc is not None and dc.get('recArg') is not None:
            return True
        short = d.rsplit('.', 1)[-1]
        # the name in the declaration's own header is not a use of it
        header = {id(a) for c in kids(body) if kind(c) == 'Command.declId' for a in atoms(c)}
        for a in atoms(body):
            if id(a) in header:
                continue
            if 'i' in a and a['i'].rsplit('.', 1)[-1] == short and a['i'] not in self.bound:
                if any(i['head'] in ('$fvar', '$mdata') for i in self.infos.get((a['p'], a['e']), [])):
                    return True
        return False

    def rename_shadowing(self, body):
        """In a function that calls itself, a pattern variable that rebinds one of its
        parameters' names (`| .next k, .succ left => … upTo left`) gets a name of its own in its
        row: where the recursion is lowered at the top, a parameter's name bound again anywhere
        in the body keeps that lowering away (issues/recursion-rebound-parameter-name.md)."""
        dc = self.const(self.declaring) if self.declaring else None
        if dc is None:
            return
        params = {b['n'] for b in dc['binders']}
        taken = {a['i'] for a in atoms(body) if 'i' in a}

        def walk(n):
            if kind(n) == 'Term.matchAlt':
                pats, rhs = kids(n)[1], kids(n)[3]
                # a variable that is a whole column's pattern names that argument itself
                whole = {id(self.unparen(p)) for alt in kids(pats) for p in kids(alt) if 't' not in p}
                binders = [a for a in atoms(pats) if 'i' in a and a['i'] in params and id(a) not in whole and
                           any(i['head'] == '$fvar' for i in self.infos.get((a.get('p'), a.get('e')), []))]
                for a in binders:
                    old = a['i']
                    new, k = old + '2', 2
                    while new in taken:
                        k += 1
                        new = old + str(k)
                    taken.add(new)
                    # the source's text stays, since the dump's spans are its offsets
                    for b in [a] + [b for b in atoms(rhs) if b.get('i') == old or b.get('i', '').startswith(old + '.')]:
                        b['i'] = new + b['i'][len(old):]
                        b['_rename'] = new
                    self.workarounds.add('recursion-rebound-parameter-name')
            for c in kids(n):
                walk(c)
        walk(body)

    def pattern_bound(self, n):
        """Names a declaration's body binds: in patterns, `fun` and `let`."""
        out = set()
        k = kind(n)
        if k is None:
            return out
        if k == 'Term.matchAlt':
            out |= {a['i'] for a in atoms(kids(n)[1]) if 'i' in a}
        elif k == 'Term.basicFun':
            out |= {a['i'] for a in atoms(kids(n)[0]) if 'i' in a}
        elif k in ('Term.letIdDecl', 'Term.doIdDecl', 'Term.letPatDecl', 'Term.doPatDecl'):
            out |= {a['i'] for a in atoms(kids(n)[0]) if 'i' in a}
        for c in kids(n):
            out |= self.pattern_bound(c)
        return out

    def command(self, cmd):
        k = kind(cmd)
        if k in ('Command.section', 'Command.namespace'):
            self.scopes.append(len(self.variables))
            return []
        if k == 'Command.end':
            # a `variable` lasts to the end of its section or namespace
            if self.scopes:
                del self.variables[self.scopes.pop():]
            return []
        if k in ('Command.eoi', 'Command.open', 'Command.attribute', 'Command.mixfix', 'Command.infix',
                 'Command.set_option'):
            return []
        if k == 'Command.moduleDoc':
            return []
        if k == 'Command.variable':
            self.variables += self.binders(kids(kids(cmd)[1]))
            return []
        if k != 'Command.declaration':
            self.todo(f'no rule for command {k}', cmd)
        mods, body = kids(cmd)
        bk = kind(body)
        self.locals_in_decl = {a['i'] for a in atoms(body) if 'i' in a}
        self.decl_holes = len(self.holes)
        LOCAL_RENAMES.clear()
        if self.applies_local(body, 'j'):
            LOCAL_RENAMES['j'] = 'jx'
            self.workarounds.add('special-forms-as-declarations')
        self.declaring = self.declared_name(body) if any(kind(x) == 'Command.declId' for x in kids(body)) else None
        # names the declaration binds: its own binders and those of the variables in scope
        self.bound = {a['i'] for x in kids(body) if kind(x) in ('Command.optDeclSig', 'Command.declSig')
                      for b in kids(kids(x)[0]) for a in atoms(kids(b)[1] if kids(b)[1:] else None) if 'i' in a}
        self.bound |= {n for n, _, _ in self.variables if n}
        self.bound |= self.pattern_bound(body)
        self.recursive = self.mentions_self(body)
        if self.recursive:
            self.rename_shadowing(body)
            self.bound |= self.pattern_bound(body)
        # the parameter Lean's structural recursion descends on, by its name where it has one;
        # `equations` names an argument the source only matches
        dc = self.const(self.declaring) if self.declaring else None
        self.rec_arg = dc.get('recArg') if dc else None
        self.rec_name = None
        if self.rec_arg is not None:
            bn = dc['binders'][self.rec_arg]['n']
            if '_@' not in bn and '✝' not in bn:
                self.rec_name = local_name(bn)
        if bk == 'Command.theorem':
            self.theorems = getattr(self, 'theorems', 0) + 1
            raise Unsupported('THEOREM')
        h = {'Command.structure': self.d_structure, 'Command.inductive': self.d_inductive,
             'Command.definition': self.d_definition, 'Command.abbrev': self.d_abbrev,
             'Command.instance': self.d_instance}.get(bk)
        if h is None:
            self.todo(f'no rule for {bk}', cmd)
        return h(mods, body)

    def applies_local(self, n, name):
        """Whether a name the source binds is applied somewhere in `n`: `j b`."""
        if not isinstance(n, dict):
            return False
        if kind(n) == 'Term.app':
            f = kids(n)[0]
            if kind(f) is None and f.get('raw') == name:
                i = self.info(f)
                if i is None or i['head'] == '$fvar':
                    return True
        return any(self.applies_local(c, name) for c in kids(n) if isinstance(c, dict))

    def module_doc(self):
        for cmd in self.commands:
            if kind(cmd) == 'Command.moduleDoc':
                body = kids(cmd)[1]['t']
                body = body[:-2] if body.endswith('-/') else body
                return ['//! ' + l.strip() if l.strip() else '//!' for l in body.strip().split('\n')]
        return []

    def lean_imports(self):
        out = []
        for m in re.finditer(rb'^(?:public )?(?:meta )?import (?:all )?([\w.]+)', self.src, re.M):
            out.append(m.group(1).decode())
        return out

    def translate(self, overrides):
        decls = []
        for cmd in self.commands:
            name = None
            if kind(cmd) == 'Command.declaration':
                try:
                    name = self.declared_name(kids(cmd)[1])
                except StopIteration:
                    name = None
            if name in overrides.get('omit', {}):
                continue
            if name in overrides.get('replace', {}):
                decls.append(overrides['replace'][name])
                continue
            try:
                docs = self.command(cmd)
                for d in docs:
                    decls.append(render(d))
            except Unsupported as u:
                src = self.text(cmd)
                tag = '// THEOREM(lean-import): proved in Lean, not yet stated here' if str(u) == 'THEOREM' \
                    else '// TODO(lean-import): ' + str(u).split(':')[0]
                decls.append(tag + '\n' + '\n'.join('// ' + l if l else '//' for l in src.split('\n')))
        rel = self.lean_module.replace('.', '/') + '.lean'
        # the source's own notices, kept as they stand (Apache-2.0 4(c)): most files are
        # Anthropic's, and the opcode maps Intel's, adapted from XED
        notices = []
        for line in self.src.decode().split('\n'):
            if not line.startswith('--'):
                break
            notices.append('//' + line[2:])
        if not notices:
            raise SystemExit(f'{rel}: no copyright notice at the head of the source')
        header = notices + [
            '//',
            '// Translated from Lean to Heather for the Heather project by',
            '// scripts/lean-import. Source: x86-model/x86/lean/' + rel + ' of',
            '// github.com/anthropics/rattle at commit',
            '// ' + UPSTREAM + '. What differs from the source,',
            '// and why, is in lib/x86/README.md.',
        ]
        for w in sorted(self.workarounds):
            header.append(f'// workaround: [[{w}]]')
        header += overrides.get('header', [])
        mine = module_path(self.lean_module)
        imports = []
        std = sorted(i for i in self.imports if not i.startswith('x86::'))
        # `.fst`, `.snd` and a tuple taken apart by a `let` are read off the value's type and need
        # no import of their own: the module is imported only where `Pair` is named.
        body = '\n'.join(decls)
        if 'pair' in std and not re.search(r'\bPair\b', body):
            std.remove('pair')
        model = [module_path(m) for m in self.lean_imports() if m.startswith('X86.')]
        extra = sorted(i for i in self.imports if i.startswith('x86::') and i not in model and i != mine)
        for i in std:
            imports.append(f'import {i};')
        for i in model:
            imports.append(f'export import {i};')
        for i in extra:
            imports.append(f'import {i};')
        doc = self.module_doc()
        chunks = ['\n'.join(header)]
        if doc:
            chunks.append('\n'.join(doc))
        if imports:
            chunks.append('\n'.join(imports))
        chunks += decls
        return '\n\n'.join(chunks) + '\n'


def atoms_nodes(n, k):
    if n is None or 'k' not in n:
        return
    if kind(n) == k:
        yield n
    for c in n['a']:
        yield from atoms_nodes(c, k)


CLOSED_WIDTH = re.compile(r'(?:X86\.)?(?:Bits|BitVec) [\d\s()+*]+')

# Syntax kinds whose names are not Python identifiers.
SPECIAL = {'BitVec.«term__#__»': 't_bits_lit', '«term[_]»': 't_list_lit', '«term∃_,_»': 't_exists',
           '«term_<|_»': 't_pipe_left', '«term_|>_»': 't_pipe_right',
           '«term__[_]_?»': 't_index_opt'}

# The name an unnamed argument takes, by its type.
PARAM_NAMES = {'Nat': 'n', 'Int': 'i', 'Bool': 'b', 'X86.Bits': 'x', 'BitVec': 'x', 'List': 'xs', 'Option': 'o'}

# Lean operator syntax -> how Heather writes it.
OPS = {
    '«term_+_»': ('arith', '+', P_ADD), '«term_-_»': ('arith', '-', P_ADD), '«term_*_»': ('arith', '*', P_MUL),
    '«term_/_»': ('arith', '/', P_MUL), '«term_%_»': ('arith', '%', P_MUL), '«term_^_»': ('arith', '^', P_POW),
    '«term_&&&_»': ('bits', '&', P_BAND), '«term_|||_»': ('bits', '|', P_BOR), '«term_^^^_»': ('bits', '⊕', P_XOR),
    '«term_<<<_»': ('bits', '<<', P_SHIFT), '«term_>>>_»': ('bits', '>>', P_SHIFT),
    '«term~~~_»': ('prefix', '~'), 'term!_': ('prefix', '!'), '«term¬_»': ('prefix', '¬'),
    '«term-_»': ('neg',),
    '«term_++_»': ('append',), '«term_&&_»': ('bool', '&&', P_AND), '«term_||_»': ('bool', '||', P_OR),
    '«term_==_»': ('eq', '=='), '«term_!=_»': ('eq', '!='),
    '«term_<_»': ('cmp', '<', False), '«term_≤_»': ('cmp', '<=', False),
    '«term_>_»': ('cmp', '<', True), '«term_≥_»': ('cmp', '<=', True),
    'X86.«term_<ᵇ_»': ('cmp', '<', False), 'X86.«term_≤ᵇ_»': ('cmp', '<=', False),
    '«term_=_»': ('prop', '=', P_CMP), '«term_≠_»': ('prop', '≠', P_CMP),
    '«term_∧_»': ('prop', '∧', P_AND), '«term_∨_»': ('prop', '∨', P_OR), '«term_↔_»': ('prop', '↔', P_LOW),
    '«term_×_»': ('pair_type',), '«term_::_»': ('cons',),
}


def read_overrides(path):
    """`//@ replace <Lean name>` ... `//@ end`, `//@ omit <Lean name>`, `//@ header` ... `//@ end`."""
    out = {'replace': {}, 'omit': {}, 'header': []}
    if not os.path.exists(path):
        return out
    cur = None
    buf = []
    for line in open(path).read().split('\n'):
        if line.startswith('//@ replace '):
            cur, buf = ('replace', line.split()[2]), []
        elif line.startswith('//@ header'):
            cur, buf = ('header', None), []
        elif line.startswith('//@ omit '):
            out['omit'][line.split()[2]] = True
        elif line.startswith('//@ end'):
            if cur[0] == 'replace':
                out['replace'][cur[1]] = '\n'.join(buf).strip('\n')
            else:
                out['header'] = buf
            cur = None
        elif cur is not None:
            buf.append(line)
    return out


def main(argv):
    args = [a for a in argv[1:] if not a.startswith('-')]
    opts = argv[1:]
    dump, source = args[0], args[1]
    out = opts[opts.index('-o') + 1] if '-o' in opts else None
    names_path = opts[opts.index('--names') + 1] if '--names' in opts else os.path.join(HERE, 'names.json')
    names = json.load(open(names_path)) if os.path.exists(names_path) else {}
    m = Module(dump, source, names)
    overrides = read_overrides(os.path.join(HERE, 'overrides', m.lean_module + '.hthr'))
    text = hygienic_holes(m.translate(overrides), m.holes, m.hygienic_used, m.hygienic_alias)
    json.dump(dict(sorted(names.items())), open(names_path, 'w'), indent=0, ensure_ascii=False)
    if out and '--names-only' not in opts:
        os.makedirs(os.path.dirname(out), exist_ok=True)
        open(out, 'w').write(text)
    elif '--names-only' not in opts:
        sys.stdout.write(text)
    if getattr(m, 'theorems', 0):
        sys.stderr.write(f'{m.lean_module}: {m.theorems} theorems kept as comments\n')
    if m.todos:
        sys.stderr.write(f'{m.lean_module}: {len(m.todos)} not translated\n')
        for t in sorted(set(m.todos)):
            sys.stderr.write(f'  {m.todos.count(t)} × {t}\n')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
