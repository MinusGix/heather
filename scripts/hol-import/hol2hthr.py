"""Translate a dumped HOL4 theory (export.sml) into a Heather module.

usage: python3 -I hol2hthr.py <dump.sexp[.xz]>[,<dump>...] <theory>[,<theory>...] <out.hthr>
           [--lib theory,...]      theories whose definitions are translated only when something needs them
           [--types-only theory,...]  theories that contribute datatypes but no definitions
           [--hints file.json]     decreases measures, fuel counters, hand-written overrides, and the
                                   definitions and datatypes that are left out on purpose (left_out)
           [--only name,...]       translate just these definitions and what they need
           [--extern module]       definitions of the --lib theories live in that Heather module; import it
           [--stub]                emit a default-valued stub for a definition that does not translate
           [--notice text]         a comment line for the head of the module (licence and copyright); repeatable
           [--report file.json]

Prototype quality (docs/surveys/sequent-hol-isa-survey.md §10). Every construct
it does not know raises Unsupported; the definition, with everything depending
on it, is left out and counted, so the report measures how much of a theory
the mapping covers. The LIB table at the end is trusted: each entry claims a
Heather expression means what a HOL library constant means.
"""
import sys, os, collections, json, lzma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sexp import parse_all, s

sys.setrecursionlimit(100000)

class Unsupported(Exception):
    pass

KEYWORDS = set('''fn def let match if else with in record inductive theorem import self type Type by have for
while return instance class section generate spec runtime owned mut break decreases calc suffices on within
register extends as refl forall exists do then end where open use impl trait struct enum true false and or not
infer absurd cong rewrite simp omega decide exact intro apply cases induction show from at to of step'''.split())

# ------------------------------------------------------------------ types

def is_ty(t, name):
    return t[0] == 'ty' and s(t[1]) == name

def fun_parts(ty):
    assert is_ty(ty, 'min$fun'), ty
    return ty[2], ty[3]

def peel(ty, n):
    doms = []
    for _ in range(n):
        d, ty = fun_parts(ty)
        doms.append(d)
    return doms, ty

def word_width(ty):
    """The width of the word type ty as a Heather expression ('64', or a width parameter), else None."""
    if is_ty(ty, 'fcp$cart') and is_ty(ty[2], 'min$bool'):
        if ty[3][0] == 'dim': return ty[3][1]
        if ty[3][0] == 'tv': return width_param(s(ty[3][1]))
        raise Unsupported('word width that is neither a numeral nor a variable')
    return None

def width_param(v):
    return 'w' + v.lstrip("'").replace("'", 'q')

WIDTH_TYPES = set()   # datatypes whose parameters are word widths

def split_tyvars(ty, widths, plain):
    """Type variables of ty in order of appearance: those standing for a word width, and the rest."""
    if ty[0] == 'tv':
        if s(ty[1]) not in plain: plain.append(s(ty[1]))
    elif ty[0] == 'ty':
        if (is_ty(ty, 'fcp$cart') and is_ty(ty[2], 'min$bool')) or s(ty[1]) in WIDTH_TYPES:
            for a in ty[2:]:
                if a[0] == 'tv' and s(a[1]) not in widths: widths.append(s(a[1]))
        else:
            for a in ty[2:]: split_tyvars(a, widths, plain)
    return widths, plain

def all_tyvars(t, acc):
    stack = [t]
    while stack:
        t = stack.pop()
        if t[0] in ('v', 'c'): tyvars_of(t[2], acc)
        elif t[0] == 'a': stack.append(t[1]); stack.append(t[2])
        elif t[0] == 'l': stack.append(t[1]); stack.append(t[2])
    return acc

def tyvar_name(v):
    return v.lstrip("'").upper().replace("'", 'Q') or 'A'

def camel(name):
    return ''.join(p[:1].upper() + p[1:] for p in name.replace("'", '_q').split('_') if p)

def key(t):
    return json.dumps(t)

# ------------------------------------------------------------------ terms

def strip_app(t):
    args = []
    while t[0] == 'a':
        args.append(t[2]); t = t[1]
    return t, args[::-1]

def mk_app(f, args):
    for a in args:
        f = ['a', f, a]
    return f

def is_const(t, name):
    return t[0] == 'c' and s(t[1]) == name

def type_of(t):
    k = t[0]
    if k in ('v', 'c'):
        return t[2]
    if k == 'num':
        return ['ty', ('s', 'num$num')]
    if k == 'a':
        return fun_parts(type_of(t[1]))[1]
    if k == 'l':
        return ['ty', ('s', 'min$fun'), t[1][2], type_of(t[2])]
    raise AssertionError(t)

def match_ty(pat, inst, sub):
    if pat[0] == 'tv':
        sub.setdefault(s(pat[1]), inst)
        return
    if pat[0] == 'dim' or inst[0] != 'ty' or pat[0] != 'ty':
        return
    for p, i in zip(pat[2:], inst[2:]):
        match_ty(p, i, sub)

def tyvars_of(ty, acc):
    if ty[0] == 'tv':
        if s(ty[1]) not in acc: acc.append(s(ty[1]))
    elif ty[0] == 'ty':
        for a in ty[2:]: tyvars_of(a, acc)
    return acc

def free_consts(t, acc):
    stack = [t]
    while stack:
        t = stack.pop()
        if t[0] == 'c': acc.add(s(t[1]))
        elif t[0] == 'a': stack.append(t[1]); stack.append(t[2])
        elif t[0] == 'l': stack.append(t[2])
    return acc

# ------------------------------------------------------------------ translator

class Translator:
    def __init__(self, forms, thys, prefix='Sq', types_only=(), hints=None):
        self.thys, self.prefix, self.fprefix = set(thys) | set(types_only), prefix, prefix.lower() + '_'
        self.types_only = set(types_only)
        self.fn_names = {}
        self.primary = getattr(Translator, 'primary_default', set())
        self.hints = hints or {}
        self.datatypes = {}      # hol type name -> dict(arity, ctors=[(const, [argtys])], fields=[...])
        self.ctor = {}           # 'thy$C' -> (type name, index)
        self.case_const = {}     # 'thy$T_CASE' -> type name
        self.accessor = {}       # 'thy$T_f' -> (type, field)
        self.fupd = {}           # 'thy$T_f_fupd' -> (type, field)
        self.artifacts = set()
        self.need_eq = set()
        self.fresh_n = 0
        self.arb_sites = []
        self.current = None
        self.pow2 = {}           # variable -> HOL term k, where a `let` bound the variable to 2 ** k
        for f in forms:
            if f[0] == 'datatype':
                self.add_datatype(f)
        changed = True
        while changed:                      # width parameters flow through nested datatypes
            changed = False
            for n, d in self.datatypes.items():
                widths, plain = [], []
                for _, argtys in d['ctors']:
                    for t in argtys: split_tyvars(t, widths, plain)
                d['mixed'] = bool(widths) and bool(plain)
                if widths and n not in WIDTH_TYPES:
                    d['width_params'] = True; WIDTH_TYPES.add(n); changed = True
        self.type_names = {self.tyname(n) for n in self.datatypes}
        self.raw_defs = [(s(f[1]), int(f[2][1]), f[3]) for f in forms if f[0] == 'definition']
        self.fns = {}            # 'thy$name' -> dict(arity, ty, clauses, defname)
        self.other = []
        for name, hyps, concl in self.raw_defs:
            if name.split('$', 1)[0] not in self.types_only:
                self.add_definition(name, hyps, concl)
        # recursion equations proved by the definition package (TFL) live among the theorems
        for f in forms:
            if f[0] == 'theorem' and len(f) > 3 and s(f[1]).split('$', 1)[0] not in self.types_only:
                self.add_definition(s(f[1]), int(f[2][1]), f[3], from_theorem=True)

    def own(self, const):
        t = const.split('$', 1)[0]
        return t in self.thys and t not in self.types_only

    # ---------------- names
    def fresh(self, base='t'):
        self.fresh_n += 1
        return '%s_%d' % (base, self.fresh_n)

    def var(self, name):
        n = ''.join(c if (c.isalnum() or c == '_') else '_q' for c in name)
        if not n or n[0].isdigit(): n = 'v' + n
        if n[0].isupper(): n = 'v_' + n
        if n in KEYWORDS or n == '_': n += '_'
        return n

    def field(self, name):
        n = name.lower()
        return n + '_' if n in KEYWORDS else n

    def tyname(self, name):
        thy, short = name.split('$', 1)
        clash = [n for n in self.datatypes if n.split('$', 1)[1] == short]
        if len(clash) > 1 and name != sorted(clash, key=lambda n: (n.split('$', 1)[0] not in self.primary, n))[0]:
            return self.prefix + camel(short) + camel(thy)
        return self.prefix + camel(short)

    def ctorname(self, const):
        base = const.split('$', 1)[1]
        n = self.prefix + (camel(base) if '_' in base else base)
        return n + 'C' if n in self.type_names else n

    def fnname(self, const):
        if const not in self.fn_names:
            n = self.fprefix + self.var(const.split('$', 1)[1]).replace('v_', '')
            base, k = n, 1
            while n in self.fn_names.values():
                k += 1; n = '%s_%d' % (base, k)
            self.fn_names[const] = n
        return self.fn_names[const]

    # ---------------- datatypes
    def add_datatype(self, f):
        name, arity = s(f[1]), int(f[2])
        thy, short = name.split('$', 1)
        ctors, params = [], []
        for c in f[3][1:]:
            cname, cty = s(c[1]), c[2]
            argtys = []
            while is_ty(cty, 'min$fun'):
                argtys.append(cty[2]); cty = cty[3]
            ctors.append((cname, argtys))
            params = [s(a[1]) for a in cty[2:]]
        fields = [s(x) for x in f[4][1:]]
        widths, plain = [], []
        for _, argtys in ctors:
            for t in argtys: split_tyvars(t, widths, plain)
        self.datatypes[name] = dict(arity=arity, ctors=ctors, fields=fields, params=params,
                                    width_params=bool(widths), mixed=bool(widths) and bool(plain))
        for i, (cname, _) in enumerate(ctors):
            self.ctor[cname] = (name, i)
        self.case_const['%s$%s_CASE' % (thy, short)] = name
        for fl in fields:
            for stem in ('%s$%s_%s' % (thy, short, fl), '%s$recordtype.%s.seldef.%s' % (thy, short, fl)):
                self.accessor[stem] = (name, fl)
                self.fupd[stem + '_fupd'] = (name, fl)
        for a in ('%s_size', 'num2%s', '%s2num', '%s_CONS', '%s_ABS', '%s_REP', '%sMAP', '%sSET', '%sSET1', '%sSET2',
                  '%sSET3', '%sSET4', '%sSET5', '%sSET6', 'recordtype.%s', '%sREL'):
            self.artifacts.add('%s$%s' % (thy, a % short))

    def ty(self, t):
        if t[0] == 'tv':
            return tyvar_name(s(t[1]))
        if t[0] == 'dim':
            raise Unsupported('bare numeric type')
        n, args = s(t[1]), t[2:]
        w = word_width(t)
        if w is not None: return 'BitVec(%s)' % w
        if n == 'fcp$cart': raise Unsupported('finite cartesian product that is not a word')
        if n == 'min$bool': return 'Bool'
        if n == 'num$num': return 'Nat'
        if n == 'min$fun': return '(%s → %s)' % (self.ty(args[0]), self.ty(args[1]))
        if n == 'pair$prod': return 'Pair<%s, %s>' % (self.ty(args[0]), self.ty(args[1]))
        if n == 'list$list': return 'List<%s>' % self.ty(args[0])
        if n == 'option$option': return 'Option<%s>' % self.ty(args[0])
        if n == 'one$one': return 'Unit'
        if n in self.datatypes:
            d = self.datatypes[n]
            if d['mixed']: raise Unsupported('datatype with both width and type parameters')
            if d['width_params']:
                ws = []
                for a in args:
                    if a[0] == 'dim': ws.append(a[1])
                    elif a[0] == 'tv': ws.append(width_param(s(a[1])))
                    else: raise Unsupported('word width that is neither a numeral nor a variable')
                return '%s(%s)' % (self.tyname(n), ', '.join(ws))
            return self.tyname(n) + ('<%s>' % ', '.join(self.ty(a) for a in args) if args else '')
        if n == 'integer$int': return 'Int'
        if n == 'sum$sum': return 'HSum<%s, %s>' % (self.ty(args[0]), self.ty(args[1]))
        if n == 'sptree$spt': return 'NatMap<%s>' % self.ty(args[0])
        raise Unsupported('type ' + n)

    def emit_datatype(self, name):
        d = self.datatypes[name]
        params = '<%s>' % ', '.join(tyvar_name(v) for v in d['params']) if d['params'] else ''
        if d['mixed']: raise Unsupported('datatype with both width and type parameters')
        if d['width_params']: params = '(%s)' % ', '.join('%s: Nat' % width_param(v) for v in d['params'])
        if not d['ctors']:
            raise Unsupported('type %s has no constructors' % name)
        if d['fields']:
            (_, argtys), = d['ctors']
            body = ', '.join('%s: %s' % (self.field(f), self.ty(t)) for f, t in zip(d['fields'], argtys))
            return 'record %s%s { %s }' % (self.tyname(name), params, body)
        cs = []
        for cname, argtys in d['ctors']:
            args = ', '.join('a%d: %s' % (i, self.ty(t)) for i, t in enumerate(argtys))
            cs.append(self.ctorname(cname) + ('(%s)' % args if argtys else ''))
        return 'inductive %s%s { %s }' % (self.tyname(name), params, ', '.join(cs))

    def datatype_deps(self, name):
        out = set()
        def walk(t):
            if t[0] == 'ty':
                if s(t[1]) in self.datatypes: out.add(s(t[1]))
                for a in t[2:]: walk(a)
        for _, argtys in self.datatypes[name]['ctors']:
            for t in argtys: walk(t)
        return out

    # ---------------- definitions
    def add_definition(self, name, hyps, concl, from_theorem=False):
        clauses = []
        def conj(t):
            h, args = strip_app(t)
            if is_const(h, 'bool$/\\') and len(args) == 2:
                conj(args[0]); conj(args[1])
            else:
                clauses.append(t)
        conj(concl)
        parsed = []
        for c in clauses:
            while True:
                h, args = strip_app(c)
                if is_const(h, 'bool$!') and len(args) == 1 and args[0][0] == 'l':
                    c = args[0][2]
                else:
                    break
            h, args = strip_app(c)
            if not (is_const(h, 'min$=') and len(args) == 2):
                if not from_theorem: self.other.append((name, 'not an equation'))
                return
            fh, pats = strip_app(args[0])
            if fh[0] != 'c' or not self.own(s(fh[1])):
                if not from_theorem: self.other.append((name, 'head is not a constant of the theory'))
                return
            parsed.append((s(fh[1]), fh[2], pats, args[1]))
        heads = collections.OrderedDict()
        for cn, cty, pats, rhs in parsed:
            heads.setdefault(cn, []).append((cty, pats, rhs))
        for cn, cls in heads.items():
            if cn in self.ctor or cn in self.case_const or cn in self.accessor or cn in self.fupd or cn in self.artifacts:
                if not from_theorem: self.other.append((name, 'datatype artifact'))
                continue
            if cn in self.fns: continue
            if not from_theorem and any('relation$WFREC' in free_consts(r, set()) for _, _, r in cls):
                self.other.append((name, 'primitive form of a recursive definition')); continue
            if 'cv$cv' in key(cls[0][0]):
                if not from_theorem: self.other.append((name, 'cv translation'))
                continue
            if hyps: self.other.append((name, 'has hypotheses')); continue
            arity = len(cls[0][1])
            if any(len(p) != arity for _, p, _ in cls):
                self.other.append((name, 'clauses of different arity')); continue
            self.fns[cn] = dict(arity=arity, ty=cls[0][0], clauses=[(p, r) for _, p, r in cls],
                                defname=name, hyps=hyps, group=list(heads))

    # ---------------- expressions
    def arb(self, t, depth=0):
        if depth > 6: raise Unsupported('no default value found')
        if t[0] == 'tv': raise Unsupported('default value at a type variable')
        w = word_width(t)
        if w is not None: return '(0: BitVec(%s))' % w
        n, args = s(t[1]), t[2:]
        if n == 'min$bool': return 'False'
        if n == 'num$num': return '(0: Nat)'
        if n == 'min$fun': return '(λ (%s: %s) => %s)' % (self.fresh('u'), self.ty(args[0]), self.arb(args[1], depth + 1))
        if n == 'pair$prod': return 'Pair(%s, %s)' % (self.arb(args[0], depth + 1), self.arb(args[1], depth + 1))
        if n == 'list$list': return '(Nil: %s)' % self.ty(t)
        if n == 'option$option': return '(None: %s)' % self.ty(t)
        if n in self.datatypes:
            tn = n
            d = self.datatypes[tn]
            if d['fields']:
                return '%s(%s)' % (self.tyname(tn), ', '.join(self.arb(a, depth + 1) for a in d['ctors'][0][1]))
            for cname, argtys in d['ctors']:
                if not argtys: return '(%s: %s)' % (self.ctorname(cname), self.ty(t))
            cname, argtys = d['ctors'][0]
            return '%s(%s)' % (self.ctorname(cname), ', '.join(self.arb(a, depth + 1) for a in argtys))
        raise Unsupported('default value at ' + n)

    def eq(self, t, a, b):
        w = word_width(t)
        if w is not None: return '(%s).eq_bit(%s)' % (a, b)
        if t[0] == 'tv': raise Unsupported('equality at a type variable')
        n = s(t[1])
        if n in ('min$bool', 'num$num', 'integer$int'): return '(%s).same(%s)' % (a, b)
        if n in self.datatypes:
            self.check_eq(t, set())
            self.need_eq.add(n)
            return '(%s).same(%s)' % (a, b)
        if n == 'option$option' or n == 'pair$prod' or n == 'list$list':
            return 'h_eq_%s(%s, %s, %s)' % (n.split('$')[1], ', '.join(self.eq_fn(x) for x in t[2:]), a, b)
        raise Unsupported('equality at ' + n)

    def check_eq(self, t, seen):
        """Raise unless equality at t can be computed (no functions or type variables inside)."""
        if t[0] == 'tv': raise Unsupported('equality at a type variable')
        if t[0] == 'dim' or word_width(t) is not None: return
        n = s(t[1])
        if n == 'min$fun': raise Unsupported('equality at a function type')
        if n in self.datatypes:
            d = self.datatypes[n]
            if d['params'] and not d['width_params']: raise Unsupported('equality at a polymorphic datatype')
            if n in seen: return
            seen.add(n)
            for _, argtys in d['ctors']:
                for a in argtys: self.check_eq(a, seen)
            return
        for a in t[2:]: self.check_eq(a, seen)

    def eq_fn(self, t):
        x, y = self.fresh('x'), self.fresh('y')
        return '(λ (%s: %s) => λ (%s: %s) => %s)' % (x, self.ty(t), y, self.ty(t), self.eq(t, x, y))

    def lam(self, f, arg_tys=None):
        """A Heather function value for the HOL function term f."""
        fty = type_of(f)
        dom, _ = fun_parts(fty)
        h, args = strip_app(f)
        if f[0] == 'l':
            v = self.var(s(f[1][1]))
            return '(λ (%s: %s) => %s)' % (v, self.ty(dom), self.tr(f[2]))
        if is_const(h, 'pair$UNCURRY') and len(args) == 1:
            p = self.fresh('p')
            return '(λ (%s: %s) => %s)' % (p, self.ty(dom), self.apply_fn(f, [p]))
        return self.tr(f)

    def apply_fn(self, f, args):
        """Apply the HOL function term f to already-translated argument strings."""
        if not args:
            return self.tr(f)
        h, hargs = strip_app(f)
        if f[0] == 'l':
            v = self.var(s(f[1][1]))
            rest = self.apply_fn(f[2], args[1:])
            if v == args[0]:
                return rest
            return '{ let %s: %s = %s; %s }' % (v, self.ty(f[1][2]), args[0], rest)
        if is_const(h, 'pair$UNCURRY') and len(hargs) == 1:
            p = args[0]
            if not p.replace('_', 'a').isalnum():
                q = self.fresh('p')
                return '{ let %s: %s = %s; %s }' % (q, self.ty(fun_parts(type_of(f))[0]), p,
                                                    self.apply_fn(hargs[0], [q + '.fst', q + '.snd'] + args[1:]))
            return self.apply_fn(hargs[0], [p + '.fst', p + '.snd'] + args[1:])
        out = self.tr(f)
        for a in args:
            out = '(%s)(%s)' % (out, a)
        return out

    def tr(self, t):
        if t[0] == 'num':
            return '(%s: Nat)' % t[1]
        if t[0] == 'v':
            return self.var(s(t[1]))
        if t[0] == 'l':
            return self.lam(t)
        h, args = strip_app(t)
        if h[0] == 'l':
            return self.apply_fn(h, [self.tr(a) for a in args])
        if h[0] == 'v':
            out = self.var(s(h[1]))
            for a in args: out = '(%s)(%s)' % (out, self.tr(a))
            return out
        return self.tr_const(t, h, args)

    def eta(self, t, h, args, arity):
        doms, _ = peel(h[2], arity)
        extra = [['v', ('s', self.fresh('e')), d] for d in doms[len(args):]]
        body = self.tr(mk_app(h, args + extra))
        for v in reversed(extra):
            body = '(λ (%s: %s) => %s)' % (s(v[1]), self.ty(v[2]), body)
        return body

    def tr_const(self, t, h, args):
        name, cty = s(h[1]), h[2]
        A = len(args)
        tr = self.tr

        def over(expr, n):
            for a in args[n:]: expr = '(%s)(%s)' % (expr, tr(a))
            return expr

        # --- constructors, cases, records of the theory
        if name in self.ctor:
            tn, i = self.ctor[name]
            d = self.datatypes[tn]
            k = len(d['ctors'][i][1])
            if A < k: return self.eta(t, h, args, k)
            cn = self.tyname(tn) if d['fields'] else self.ctorname(name)
            if k == 0: return '(%s: %s)' % (cn, self.ty(cty))
            return '%s(%s)' % (cn, ', '.join(tr(a) for a in args))
        if name in self.case_const:
            tn = self.case_const[name]
            d = self.datatypes[tn]
            k = 1 + len(d['ctors'])
            if A < k: return self.eta(t, h, args, k)
            res_ty = type_of(mk_app(h, args[:k]))
            arms = []
            for (cname, argtys), f in zip(d['ctors'], args[1:k]):
                arms.append(self.arm(self.tyname(tn) if d['fields'] else self.ctorname(cname), len(argtys), f))
            return over('(match %s { %s }: %s)' % (tr(args[0]), ', '.join(arms), self.ty(res_ty)), k)
        if name in self.accessor:
            if A < 1: return self.eta(t, h, args, 1)
            return over('(%s).%s' % (tr(args[0]), self.field(self.accessor[name][1])), 1)
        if name in self.fupd:
            if A < 2: return self.eta(t, h, args, 2)
            return over(self.record_update(mk_app(h, args[:2])), 2)
        if name in self.fns:
            f = self.fns[name]
            k = f['arity']
            if A < k: return self.eta(t, h, args, k)
            widths, tvs = split_tyvars(f['ty'], [], [])
            targs, wargs = '', []
            if tvs or widths:
                sub = {}
                match_ty(f['ty'], cty, sub)
                if tvs: targs = '<%s>' % ', '.join(self.ty(sub[v]) for v in tvs)
                for v in widths:
                    w = sub[v]
                    if w[0] == 'dim': wargs.append(w[1])
                    elif w[0] == 'tv': wargs.append(width_param(s(w[1])))
                    else: raise Unsupported('word width that is neither a numeral nor a variable')
            call = '%s%s(%s)' % (self.fnname(name), targs, ', '.join(wargs + [tr(a) for a in args[:k]]))
            if k == 0 and not wargs: call = self.fnname(name) + targs
            return over(call, k)
        if self.own(name):
            raise Unsupported('theory constant without a usable definition: ' + name)

        # --- special forms
        if name == 'bool$COND':
            if A < 3: return self.eta(t, h, args, 3)
            ty = self.ty(type_of(args[1]))
            return over('(if %s { %s } else { %s }: %s)' % (tr(args[0]), tr(args[1]), tr(args[2]), ty), 3)
        if name in ('bool$LET', 'bool$literal_case'):
            if A < 2: return self.eta(t, h, args, 2)
            # `let d = 2 ** k in … n DIV d …`: remember that d is a power of two while its body is translated.
            k, f0 = pow2_exponent(self, args[1]), args[0]
            if k is not None and k[0] == 'num' and f0[0] == 'l' and not binds(f0[2], s(f0[1][1])):
                saved = self.pow2
                self.pow2 = dict(saved); self.pow2[s(f0[1][1])] = k
                try: return over(self.apply_fn(f0, [tr(args[1])]), 2)
                finally: self.pow2 = saved
            return over(self.apply_fn(args[0], [tr(args[1])]), 2)
        if name == 'min$=':
            if A < 2: return self.eta(t, h, args, 2)
            return self.eq(type_of(args[0]), tr(args[0]), tr(args[1]))
        if name == 'pair$UNCURRY':
            if A < 2: return self.lam(t) if A == 1 else self.eta(t, h, args, 2)
            return self.apply_fn(mk_app(h, args[:1]), [tr(a) for a in args[1:]])
        if name == 'pair$pair_CASE':
            if A < 2: return self.eta(t, h, args, 2)
            return over(self.pair_case(args[0], args[1]), 2)
        if name == 'option$option_CASE':
            if A < 3: return self.eta(t, h, args, 3)
            ty = self.ty(type_of(args[1]))
            return over('(match %s { None => %s, %s }: %s)' % (tr(args[0]), tr(args[1]), self.arm('Some', 1, args[2]), ty), 3)
        if name == 'bool$IN':
            if A < 2: return self.eta(t, h, args, 2)
            elems, rest = [], args[1]
            sh, sargs = strip_app(rest)
            if is_const(sh, 'list$LIST_TO_SET') and len(sargs) == 1:      # MEM x l
                y = self.fresh('m')
                ety = type_of(args[0])
                return '(%s).any_bit((λ (%s: %s) => %s))' % (tr(sargs[0]), y, self.ty(ety), self.eq(ety, tr(args[0]), y))
            while True:
                rh, rargs = strip_app(rest)
                if is_const(rh, 'pred_set$INSERT') and len(rargs) == 2:
                    elems.append(rargs[0]); rest = rargs[1]
                elif is_const(rh, 'pred_set$EMPTY') and not rargs:
                    break
                else:
                    raise Unsupported('membership in a set that is not a literal')
            x = self.fresh('m')
            ety = type_of(args[0])
            tests = ' || '.join(self.eq(ety, x, tr(e)) for e in elems) or 'False'
            return '{ let %s: %s = %s; (%s) }' % (x, self.ty(ety), tr(args[0]), tests)
        if name == 'sum$sum_CASE':
            if A < 3: return self.eta(t, h, args, 3)
            ty = self.ty(type_of(mk_app(h, args[:3])))
            return over('(match %s { %s, %s }: %s)' % (tr(args[0]), self.arm('HInl', 1, args[1]), self.arm('HInr', 1, args[2]), ty), 3)
        if name == 'list$list_CASE':
            if A < 3: return self.eta(t, h, args, 3)
            ty = self.ty(type_of(args[1]))
            return over('(match %s { Nil => %s, %s }: %s)' % (tr(args[0]), tr(args[1]), self.arm('Cons', 2, args[2]), ty), 3)
        if name in ('arithmetic$num_CASE', 'prim_rec$num_CASE'):
            if A < 3: return self.eta(t, h, args, 3)
            ty = self.ty(type_of(args[1]))
            return over('(match %s { Zero => %s, %s }: %s)' % (tr(args[0]), tr(args[1]), self.arm('Succ', 1, args[2]), ty), 3)
        if name == 'bool$ARB':
            self.arb_sites.append(self.current)
            return over(self.arb(cty), 0)
        if name == 'words$n2w':
            if A < 1: return self.eta(t, h, args, 1)
            w = word_width(fun_parts(cty)[1])
            if w is None: raise Unsupported('n2w at a non-word type')
            if args[0][0] == 'num' and w.isdigit(): return '(%s: BitVec(%s))' % (args[0][1], w)
            return over('(BitVec::ofNat(%s): BitVec(%s))' % (tr(args[0]), w), 1)

        # --- table-driven library constants
        if name in LIB:
            k, fn = LIB[name]
            if A < k: return self.eta(t, h, args, k)
            return over(fn(self, cty, [tr(a) for a in args[:k]], args[:k]), k)
        raise Unsupported('library constant ' + name)

    def pair_case(self, scrut, f):
        return self.apply_fn(['a', ['c', ('s', 'pair$UNCURRY'), ['ty', ('s', 'min$fun'), type_of(f),
                              ['ty', ('s', 'min$fun'), type_of(scrut), fun_parts(fun_parts(type_of(f))[1])[1]]]], f],
                             [self.tr(scrut)])

    def arm(self, ctor, k, f):
        names, g = [], f
        for _ in range(k):
            if g[0] == 'l':
                names.append(self.var(s(g[1][1]))); g = g[2]
            else:
                g = None; break
        if g is None or len(set(names)) != k:
            names = [self.fresh('c') for _ in range(k)]
        pat = ctor + ('(%s)' % ', '.join(names) if k else '')
        return '%s => %s' % (pat, self.apply_fn(f, names))

    def record_update(self, t):
        updates, base = [], t
        while True:
            h, args = strip_app(base)
            if h[0] == 'c' and s(h[1]) in self.fupd and len(args) == 2:
                updates.append((self.fupd[s(h[1])], args[0])); base = args[1]
            else:
                break
        tn = updates[0][0][0]
        d = self.datatypes[tn]
        seen, vals = set(), {}
        for (_, fl), g in updates:           # outermost first: the outer update wins
            if fl in seen: continue
            seen.add(fl); vals[fl] = g
        def value(g, old):
            gh, gargs = strip_app(g)
            if is_const(gh, 'combin$K') and len(gargs) == 1:
                return self.tr(gargs[0])
            if old is None: raise Unsupported('record literal with a non-constant field update')
            return self.apply_fn(g, [old])
        if is_const(base, 'bool$ARB'):
            if set(vals) != set(d['fields']):
                raise Unsupported('record literal leaving fields unspecified')
            return '%s(%s)' % (self.tyname(tn), ', '.join(value(vals[f], None) for f in d['fields']))
        b = self.tr(base)
        simple = b.replace('_', 'a').isalnum()
        name = b if simple else self.fresh('r')
        body = '%s with { %s }' % (name, ', '.join('%s = %s' % (self.field(f), value(vals[f], '%s.%s' % (name, self.field(f))))
                                                    for f in d['fields'] if f in vals))
        return '(%s)' % body if simple else '{ let %s: %s = %s; %s }' % (name, self.ty(type_of(base)), b, body)

    # ---------------- pattern matching
    def pat_kind(self, p):
        """('var', name) | ('ctor', heather ctor, [subpatterns], key) | ('lit', expr)"""
        if p[0] == 'v': return ('var', self.var(s(p[1])))
        if p[0] == 'num':
            return ('ctor', 'Zero', [], 'Zero') if p[1] == '0' else ('lit', '(%s: Nat)' % p[1])
        h, args = strip_app(p)
        if h[0] != 'c': raise Unsupported('pattern with a variable head')
        n = s(h[1])
        if n in self.ctor:
            tn, i = self.ctor[n]
            d = self.datatypes[tn]
            return ('ctor', self.tyname(tn) if d['fields'] else self.ctorname(n), args, n)
        std = {'num$SUC': 'Succ', 'pair$,': 'Pair', 'list$NIL': 'Nil', 'list$CONS': 'Cons', 'option$NONE': 'None',
               'option$SOME': 'Some', 'bool$T': 'True', 'bool$F': 'False', 'num$0': 'Zero',
               'sum$INL': 'HInl', 'sum$INR': 'HInr'}
        if n in std: return ('ctor', std[n], args, std[n])
        if n == 'words$n2w' and args and args[0][0] == 'num':
            return ('lit', '(BitVec::ofNat(%s): BitVec(%s))' % (args[0][1], word_width(type_of(p))))
        raise Unsupported('pattern ' + n)

    def ctors_of(self, ty):
        """[(key, heather ctor, [arg types])] for matching at HOL type ty."""
        n, args = s(ty[1]), ty[2:]
        if n == 'num$num': return [('Zero', 'Zero', []), ('Succ', 'Succ', [ty])]
        if n == 'min$bool': return [('True', 'True', []), ('False', 'False', [])]
        if n == 'pair$prod': return [('Pair', 'Pair', list(args))]
        if n == 'list$list': return [('Nil', 'Nil', []), ('Cons', 'Cons', [args[0], ty])]
        if n == 'option$option': return [('None', 'None', []), ('Some', 'Some', [args[0]])]
        if n == 'sum$sum': return [('HInl', 'HInl', [args[0]]), ('HInr', 'HInr', [args[1]])]
        tn = n
        d = self.datatypes[tn]
        sub = dict(zip(d['params'], args))
        def inst(t):
            if t[0] == 'tv': return sub.get(s(t[1]), t)
            if t[0] == 'ty': return t[:2] + [inst(a) for a in t[2:]]
            return t
        return [(cn, self.tyname(tn) if d['fields'] else self.ctorname(cn), [inst(a) for a in argtys])
                for cn, argtys in d['ctors']]

    def compile_match(self, scruts, rows, res_ty):
        """scruts: [(name, hol type)]; rows: [(patterns, [(var, expr)], rhs)]."""
        if not rows:
            self.arb_sites.append(self.current)
            return self.arb(res_ty)
        pats, binds, rhs = rows[0]
        kinds = [self.pat_kind(p) for p in pats]
        col = next((i for i, k in enumerate(kinds) if k[0] != 'var'), None)
        if col is None:
            lets = list(binds) + [(k[1], sc[0], sc[1]) for k, sc in zip(kinds, scruts) if k[1] != sc[0]]
            body = self.tr(rhs)
            if not lets: return body
            return '{ %s%s }' % (''.join('let %s: %s = %s; ' % (v, self.ty(ty), e) for v, e, ty in lets), body)
        sname, sty = scruts[col]
        rest_scruts = scruts[:col] + scruts[col + 1:]
        def without(ps): return ps[:col] + ps[col + 1:]
        if kinds[col][0] == 'lit':
            lit = kinds[col][1]
            yes, no = [], []
            for ps, bs, r in rows:
                k = self.pat_kind(ps[col])
                if k[0] == 'var':
                    nb = bs + ([(k[1], sname, sty)] if k[1] != sname else [])
                    yes.append((without(ps), nb, r)); no.append((ps, bs, r))
                elif k[0] == 'lit' and k[1] == lit:
                    yes.append((without(ps), bs, r))
                else:
                    no.append((ps, bs, r))
            return '(if %s { %s } else { %s }: %s)' % (self.eq(sty, sname, lit), self.compile_match(rest_scruts, yes, res_ty),
                                                    self.compile_match(scruts, no, res_ty), self.ty(res_ty))
        arms = []
        for ckey, cname, argtys in self.ctors_of(sty):
            names = None
            sel = []
            for ps, bs, r in rows:
                k = self.pat_kind(ps[col])
                if k[0] == 'lit':
                    raise Unsupported('literal and constructor patterns mixed in one column')
                if k[0] == 'ctor' and k[3] == ckey:
                    if names is None:
                        names = []
                        for sp in k[2]:
                            sk = self.pat_kind(sp)
                            nm = sk[1] if sk[0] == 'var' else self.fresh('c')
                            if nm in names or any(nm == sc[0] for sc in scruts): nm = self.fresh('c')
                            names.append(nm)
                    sel.append(('c', ps, bs, r, k[2]))
                elif k[0] == 'var':
                    sel.append(('v', ps, bs, r, k[1]))
            if names is None: names = [self.fresh('c') for _ in argtys]
            new_scruts = [(n, t) for n, t in zip(names, argtys)] + rest_scruts
            new_rows = []
            for kind, ps, bs, r, extra in sel:
                if kind == 'c':
                    new_rows.append((list(extra) + without(ps), bs, r))
                else:
                    wild = [['v', ('s', '_w%d' % i), t] for i, t in enumerate(argtys)]
                    nb = bs + ([(extra, sname, sty)] if extra != sname else [])
                    new_rows.append((wild + without(ps), nb, r))
            body = self.compile_match(new_scruts, new_rows, res_ty)
            arms.append('%s%s => %s' % (cname, '(%s)' % ', '.join(names) if names else '', body))
        return '(match %s { %s }: %s)' % (sname, ', '.join(arms), self.ty(res_ty))

    def emit_fn(self, cname):
        f = self.fns[cname]
        self.current = cname
        k = f['arity']
        doms, res = peel(f['ty'], k)
        widths, tvs = split_tyvars(f['ty'], [], [])
        if set(widths) & set(tvs): raise Unsupported('type variable used both as a width and as a type')
        inner = []
        for pats, rhs in f['clauses']:
            for p in pats: all_tyvars(p, inner)
            all_tyvars(rhs, inner)
        if set(inner) - set(widths) - set(tvs): raise Unsupported('type variable that the function type does not fix')
        generics = '<%s>' % ', '.join(tyvar_name(v) for v in tvs) if tvs else ''
        first = f['clauses'][0][0]
        params = []
        for i, p in enumerate(first):
            nm = self.var(s(p[1])) if p[0] == 'v' else 'p%d' % i
            if nm in params: nm = 'p%d' % i
            params.append(nm)
        scruts = list(zip(params, doms))
        rows = [(list(p), [], r) for p, r in f['clauses']]
        # wildcard pattern variables must not be bound: compile_match names them _wN
        body = self.compile_match(scruts, rows, res)
        if k == 0 and not widths:
            if generics: raise Unsupported('polymorphic constant')
            return 'def %s: %s = %s;' % (self.fnname(cname), self.ty(res), body)
        sig = ', '.join(['%s: Nat' % width_param(v) for v in widths] + ['%s: %s' % (n, self.ty(d)) for n, d in scruts])
        dec = self.hints.get('decreases', {}).get(cname)
        fuel = self.hints.get('fuel', {}).get(cname)
        if fuel:
            # Recursion on a counter instead of the HOL well-founded measure; equal to the HOL function
            # only while the fuel suffices, which the hint asserts and nothing here proves.
            fn = self.fnname(cname)
            names = ', '.join([width_param(v) for v in widths] + [n for n, _ in scruts])
            inner = body.replace(fn + '(', fn + '_fuel(fuel_k, ')
            return ('// FUEL %s (hint): the HOL definition recurses on a well-founded measure.\n'
                    'fn %s_fuel%s(fuel: Nat, %s) → %s { (match fuel { Zero => %s, Succ(fuel_k) => %s }: %s) }\n'
                    'fn %s%s(%s) → %s { %s_fuel(%s, %s) }') % (fuel, fn, generics, sig, self.ty(res), self.arb(res), inner,
                                                              self.ty(res), fn, generics, sig, self.ty(res), fn, fuel, names)
        return 'fn %s%s(%s) → %s%s { %s }' % (self.fnname(cname), generics, sig, self.ty(res),
                                              ' decreases ' + dec if dec else '', body)

    def emit_stub(self, cname, why):
        f = self.fns[cname]
        k = f['arity']
        doms, res = peel(f['ty'], k)
        widths, tvs = split_tyvars(f['ty'], [], [])
        if tvs: raise Unsupported('stub of a polymorphic function')
        sig = ', '.join(['%s: Nat' % width_param(v) for v in widths] + ['p%d: %s' % (i, self.ty(d)) for i, d in enumerate(doms)])
        note = '// STUB (%s): not the HOL definition.\n' % why
        if k == 0 and not widths:
            return note + 'def %s: %s = %s;' % (self.fnname(cname), self.ty(res), self.arb(res))
        return note + 'fn %s(%s) → %s { %s }' % (self.fnname(cname), sig, self.ty(res), self.arb(res))

    def var(self, name):  # noqa: F811  (wildcards from compile_match)
        if name.startswith('_w'): return '_'
        n = ''.join(c if (c.isalnum() or c == '_') else '_q' for c in name)
        if not n or n[0].isdigit(): n = 'v' + n
        if n[0].isupper(): n = 'v_' + n
        if n in KEYWORDS or n == '_': n += '_'
        return n


# ------------------------------------------------------------------ library table

def binds(t, name):
    """Whether the term binds a variable of this name anywhere."""
    if t[0] == 'l': return s(t[1][1]) == name or binds(t[2], name)
    if t[0] == 'a': return binds(t[1], name) or binds(t[2], name)
    return False

def pow2_exponent(tr, d):
    """The HOL term k when d is the numeral 2 (k = 1), `2 ** k`, or a variable a `let` bound to one; else None."""
    if d[0] == 'num':
        return ['num', '1'] if str(d[1]) == '2' else None
    if d[0] == 'v':
        return tr.pow2.get(s(d[1]))
    h, args = strip_app(d)
    if is_const(h, 'arithmetic$EXP') and len(args) == 2 and args[0][0] == 'num' and str(args[0][1]) == '2':
        return args[1]
    return None

def by_pow2(method, shifted):
    """`n DIV d` and `n MOD d`. At a divisor that is syntactically a power of two the quotient is a shift
    (hol_prelude's h_div_pow2 and h_mod_pow2, proved equal to `div` and `mod` there): Heather's evaluators run
    a shift on a numeral of any width, and `Nat::div` only on small ones."""
    def go(tr, cty, a, raw):
        k = pow2_exponent(tr, raw[1])
        if k is None: return '(%s).%s(%s)' % (a[0], method, a[1])
        return '%s(%s, %s)' % (shifted, a[0], tr.tr(k))
    return go

def m(method):          # receiver.method(rest...)
    return lambda tr, cty, a, raw: '(%s).%s(%s)' % (a[0], method, ', '.join(a[1:]))

def f(fn):              # fn(args...)
    return lambda tr, cty, a, raw: '%s(%s)' % (fn, ', '.join(a))

def op(sym):
    return lambda tr, cty, a, raw: '(%s %s %s)' % (a[0], sym, a[1])

def res_width(cty, k):
    w = word_width(peel(cty, k)[1])
    if w is None: raise Unsupported('result is not a word')
    return w

def arg_width(raw, i):
    w = word_width(type_of(raw[i]))
    if w is None: raise Unsupported('argument is not a word')
    return w

LIB = {
    'bool$T': (0, lambda *_: 'True'), 'bool$F': (0, lambda *_: 'False'),
    'bool$/\\': (2, op('&&')), 'bool$\\/': (2, op('||')),
    'bool$~': (1, lambda tr, cty, a, raw: '(!%s)' % a[0]),
    'min$==>': (2, lambda tr, cty, a, raw: '((!%s) || %s)' % (a[0], a[1])),
    'num$0': (0, lambda *_: '(0: Nat)'),
    'num$SUC': (1, f('Succ')),
    'arithmetic$+': (2, op('+')), 'arithmetic$*': (2, op('*')),
    'arithmetic$-': (2, m('sub')),
    'arithmetic$DIV': (2, by_pow2('div', 'h_div_pow2')), 'arithmetic$MOD': (2, by_pow2('mod', 'h_mod_pow2')),
    'arithmetic$EXP': (2, m('pow')),
    'prim_rec$<': (2, f('h_lt')), 'arithmetic$<=': (2, m('leb')),
    'arithmetic$>': (2, lambda tr, cty, a, raw: 'h_lt(%s, %s)' % (a[1], a[0])),
    'arithmetic$>=': (2, lambda tr, cty, a, raw: '(%s).leb(%s)' % (a[1], a[0])),
    'arithmetic$EVEN': (1, f('h_even')), 'arithmetic$ODD': (1, lambda tr, cty, a, raw: '(!h_even(%s))' % a[0]),
    'arithmetic$MIN': (2, f('h_min')), 'arithmetic$MAX': (2, f('h_max')),
    'prim_rec$PRE': (1, m('pred')),
    'pair$,': (2, f('Pair')),
    'pair$FST': (1, lambda tr, cty, a, raw: '(%s).fst' % a[0]),
    'pair$SND': (1, lambda tr, cty, a, raw: '(%s).snd' % a[0]),
    'option$SOME': (1, f('Some')),
    'option$NONE': (0, lambda tr, cty, a, raw: '(None: %s)' % tr.ty(cty)),
    'option$IS_SOME': (1, lambda tr, cty, a, raw: '(match %s { None => False, Some(_) => True }: Bool)' % a[0]),
    'option$IS_NONE': (1, lambda tr, cty, a, raw: '(match %s { None => True, Some(_) => False }: Bool)' % a[0]),
    'list$NIL': (0, lambda tr, cty, a, raw: '(Nil: %s)' % tr.ty(cty)),
    'list$CONS': (2, f('Cons')),
    'list$APPEND': (2, m('append')), 'list$LENGTH': (1, m('len')), 'list$REVERSE': (1, m('rev')),
    'list$MAP': (2, lambda tr, cty, a, raw: '(%s).map(%s)' % (a[1], a[0])),
    'list$FOLDL': (3, lambda tr, cty, a, raw: '(%s).foldl(%s, %s)' % (a[2], a[0], a[1])),
    'list$FOLDR': (3, lambda tr, cty, a, raw: '(%s).foldr(%s, %s)' % (a[2], a[0], a[1])),
    'list$TAKE': (2, lambda tr, cty, a, raw: '(%s).take(%s)' % (a[1], a[0])),
    'list$DROP': (2, lambda tr, cty, a, raw: '(%s).drop(%s)' % (a[1], a[0])),
    'list$GENLIST': (2, lambda tr, cty, a, raw: 'List::range(%s).map(%s)' % (a[1], a[0])),
    'rich_list$REPLICATE': (2, lambda tr, cty, a, raw: 'List::replicate<%s>(%s, %s)' % (tr.ty(type_of(raw[1])), a[1], a[0])),
    'list$EVERY': (2, lambda tr, cty, a, raw: '(%s).all_bit(%s)' % (a[1], a[0])),
    'list$EXISTS': (2, lambda tr, cty, a, raw: '(%s).any_bit(%s)' % (a[1], a[0])),
    'option$THE': (1, lambda tr, cty, a, raw: '(match %s { None => %s, Some(the_x) => the_x }: %s)' % (a[0], tr.arb(peel(cty, 1)[1]), tr.ty(peel(cty, 1)[1]))),
    'option$OPTION_MAP': (2, lambda tr, cty, a, raw: '(match %s { None => None, Some(map_x) => Some((%s)(map_x)) }: %s)' % (a[1], a[0], tr.ty(peel(cty, 2)[1]))),
    'arithmetic$ABS_DIFF': (2, f('h_abs_diff')),
    'combin$UPDATE': (4, lambda tr, cty, a, raw: '(if %s { %s } else { (%s)(%s) }: %s)' % (tr.eq(type_of(raw[0]), a[3], a[0]), a[1], a[2], a[3], tr.ty(type_of(raw[1])))),
    'words$word_L': (0, lambda tr, cty, a, raw: 'h_int_min(%s)' % word_width(cty)),
    'words$word_T': (0, lambda tr, cty, a, raw: '(BitVec::all_ones(): BitVec(%s))' % word_width(cty)),
    'alist$ALOOKUP': (2, lambda tr, cty, a, raw: 'h_alookup<%s, %s>(%s, %s, %s)' % (tr.ty(type_of(raw[1])), tr.ty(peel(cty, 2)[1][2]), tr.eq_fn(type_of(raw[1])), a[0], a[1])),
    'integer$int_mul': (2, m('mul')), 'integer$int_add': (2, m('add')), 'integer$int_sub': (2, m('sub')),
    'list$EL': (2, lambda tr, cty, a, raw: 'h_el<%s>(%s, %s, %s)' % (tr.ty(peel(cty, 2)[1]), tr.arb(peel(cty, 2)[1]), a[0], a[1])),
    'list$HD': (1, lambda tr, cty, a, raw: 'h_el<%s>(%s, (0: Nat), %s)' % (tr.ty(peel(cty, 1)[1]), tr.arb(peel(cty, 1)[1]), a[0])),
    'list$TL': (1, m('tail')),
    'words$word_lsb': (1, lambda tr, cty, a, raw: '(%s).bit_at((0: Nat))' % a[0]),
    'bit$LOG2': (1, f('h_log2')),
    'bit$BIT': (2, f('h_bit')),
    'sum$INL': (1, lambda tr, cty, a, raw: '(HInl(%s): %s)' % (a[0], tr.ty(peel(cty, 1)[1]))),
    'sum$INR': (1, lambda tr, cty, a, raw: '(HInr(%s): %s)' % (a[0], tr.ty(peel(cty, 1)[1]))),
    'integer$int_div': (2, f('h_int_div')),
    'words$word_quot': (2, m('sdiv')), 'words$word_rem': (2, m('srem')),
    'words$bit_count': (1, m('count_ones')),
    'bit$BIT_REVERSE': (2, f('h_bit_reverse')),
    'words$add_with_carry': (1, lambda tr, cty, a, raw: 'h_add_with_carry(%s, %s)' % (word_width(peel(cty, 1)[1][2]), a[0])),
    'integer$Num': (1, m('toNat')), 'integer$ABS': (1, m('abs')),
    'integer$int_of_num': (1, f('OfNat')), 'integer$int_neg': (1, m('neg')),
    'integer$int_le': (2, m('leb')), 'integer$int_lt': (2, lambda tr, cty, a, raw: '(!(%s).leb(%s))' % (a[1], a[0])),
    'integer_word$w2i': (1, m('toInt')),
    'integer_word$i2w': (1, lambda tr, cty, a, raw: '(BitVec::ofInt(%s): BitVec(%s))' % (a[0], res_width(cty, 1))),
    'sptree$LN': (0, lambda tr, cty, a, raw: '(MEmpty: %s)' % tr.ty(cty)),
    'sptree$insert': (3, lambda tr, cty, a, raw: 'nat_map_set(%s, %s, %s)' % (a[2], a[0], a[1])),
    'sptree$lookup': (2, lambda tr, cty, a, raw: 'nat_map_get(%s, %s)' % (a[1], a[0])),
    'combin$K': (2, lambda tr, cty, a, raw: a[0]),
    'combin$I': (1, lambda tr, cty, a, raw: a[0]),
    'combin$o': (3, lambda tr, cty, a, raw: '(%s)((%s)(%s))' % (a[0], a[1], a[2])),
    # words
    'words$w2n': (1, m('toNat')),
    'words$word_add': (2, m('add')), 'words$word_sub': (2, m('sub')), 'words$word_mul': (2, m('mul')),
    'words$word_and': (2, m('band')), 'words$word_or': (2, m('bor')), 'words$word_xor': (2, m('bxor')),
    'words$word_1comp': (1, m('complement')), 'words$word_2comp': (1, m('neg')),
    'words$word_lsl': (2, m('shift_left')), 'words$word_lsr': (2, m('shift_right')),
    'words$word_asr': (2, m('arithmetic_shift_right')),
    'words$word_ror': (2, m('rotr')), 'words$word_rol': (2, m('rotl')),
    'words$word_lo': (2, m('unsigned_lt_bit')), 'words$word_ls': (2, m('unsigned_le_bit')),
    'words$word_hi': (2, lambda tr, cty, a, raw: '(%s).unsigned_lt_bit(%s)' % (a[1], a[0])),
    'words$word_hs': (2, lambda tr, cty, a, raw: '(%s).unsigned_le_bit(%s)' % (a[1], a[0])),
    'words$word_lt': (2, m('signed_lt_bit')),
    'words$word_gt': (2, lambda tr, cty, a, raw: '(%s).signed_lt_bit(%s)' % (a[1], a[0])),
    'words$word_le': (2, lambda tr, cty, a, raw: '(!(%s).signed_lt_bit(%s))' % (a[1], a[0])),
    'words$word_ge': (2, lambda tr, cty, a, raw: '(!(%s).signed_lt_bit(%s))' % (a[0], a[1])),
    'words$word_msb': (1, m('sign_bit')),
    'words$word_bit': (2, lambda tr, cty, a, raw: '(%s).bit_at(%s)' % (a[1], a[0])),
    'fcp$fcp_index': (2, m('bit_at')),
    'words$w2w': (1, lambda tr, cty, a, raw: 'BitVec::widen_bits(%s, %s, %s, False)' % (res_width(cty, 1), arg_width(raw, 0), a[0])),
    'words$sw2sw': (1, lambda tr, cty, a, raw: '(%s).sresize(%s)' % (a[0], res_width(cty, 1))),
    'words$word_div': (2, m('udiv')), 'words$word_mod': (2, m('urem')),
    'words$word_extract': (3, lambda tr, cty, a, raw: 'h_extract(%s, %s, %s, %s, %s)' % (res_width(cty, 3), arg_width(raw, 2), a[0], a[1], a[2])),
    'words$word_bits': (3, lambda tr, cty, a, raw: 'h_bits(%s, %s, %s)' % (a[0], a[1], a[2])),
    'words$word_concat': (2, lambda tr, cty, a, raw: 'h_concat(%s, %s, %s, %s, %s)' % (res_width(cty, 2), arg_width(raw, 0), arg_width(raw, 1), a[0], a[1])),
}


def main():
    dump, thy, out = sys.argv[1:4]
    only = None
    report = None
    types_only, hints, stub, lib_thys, extern, notices = [], {}, False, [], None, []
    rest = sys.argv[4:]
    while rest:
        flag = rest.pop(0)
        if flag == '--only': only = rest.pop(0).split(',')
        elif flag == '--report': report = rest.pop(0)
        elif flag == '--types-only': types_only = rest.pop(0).split(',')
        elif flag == '--hints': hints = json.load(open(rest.pop(0)))
        elif flag == '--stub': stub = True
        elif flag == '--lib': lib_thys = rest.pop(0).split(',')
        elif flag == '--extern': extern = rest.pop(0)
        elif flag == '--notice': notices.append(rest.pop(0))
        else: raise SystemExit('unknown flag ' + flag)
    forms = []
    for d in dump.split(','):
        forms.extend(parse_all((lzma.open(d, 'rt') if d.endswith('.xz') else open(d)).read()))
    sources = [s(f[1]) for f in forms if f[0] == 'source']
    thys = thy.split(',')
    Translator.primary_default = set(thys)
    T = Translator(forms, thys + lib_thys, types_only=types_only, hints=hints)

    # dependency closure and order over the theory's own functions
    deps = {}
    for c, fdef in T.fns.items():
        acc = set()
        for pats, rhs in fdef['clauses']:
            free_consts(rhs, acc)
        deps[c] = {d for d in acc if d in T.fns and d != c}
    wanted = [c for c in T.fns if c.split('$', 1)[0] in thys]
    if only:
        todo = [t + '$' + n for n in only for t in thys]
        wanted_set = set()
        while todo:
            c = todo.pop()
            if c in wanted_set or c not in T.fns: continue
            wanted_set.add(c); todo.extend(deps[c])
        wanted = [c for c in T.fns if c in wanted_set]
    overrides = hints.get('override', {})

    emitted, failed, order, state, stubbed = {}, {}, [], {}, {}
    def visit(c, stack):
        if c in state:
            if state[c] == 'open': raise Unsupported('mutual recursion through ' + c)
            return
        state[c] = 'open'
        try:
            for d in ([] if c in overrides or (extern and c.split('$', 1)[0] not in thys) else sorted(deps[c])):
                visit(d, stack + [c])
                if d in failed: raise Unsupported('depends on ' + d.split('$', 1)[1])
            if extern and c.split('$', 1)[0] not in thys:
                T.fnname(c); state[c] = 'done'; return
            emitted[c] = overrides[c] if c in overrides else T.emit_fn(c)
            order.append(c)
        except (Unsupported, RecursionError) as e:
            why = str(e) or 'term too deep'
            try:
                if not stub or why.startswith('depends on'): raise Unsupported(why)
                emitted[c] = T.emit_stub(c, why)
                order.append(c); stubbed[c] = why
            except Unsupported as e2:
                failed[c] = why if str(e2) == why else '%s; and no stub: %s' % (why, e2)
        state[c] = 'done'
    for c in wanted:
        try:
            visit(c, [])
        except Unsupported as e:
            failed[c] = str(e)

    # datatypes used, in dependency order
    used_types, dt_failed = [], {}
    def need_type(n):
        if n in used_types or n in dt_failed: return
        for d in sorted(T.datatype_deps(n)):
            if d != n: need_type(d)
        try:
            T.emit_datatype(n); used_types.append(n)
        except Unsupported as e:
            dt_failed[n] = str(e)
    for n in T.datatypes:
        need_type(n)
    text = '\n'.join(emitted[c] for c in order)
    mentioned = [n for n in used_types if only is None or T.tyname(n) in text]
    # close under field dependencies
    closed = []
    def close(n):
        if n in closed: return
        for d in sorted(T.datatype_deps(n)):
            if d != n and d in used_types: close(d)
        closed.append(n)
    for n in mentioned: close(n)

    lines = ['// Generated by scripts/hol-import (hol2hthr.py) from the HOL4 theories %s. Do not edit.' % ', '.join(thys)]
    lines += ['// Source: %s' % src for src in sources] + ['// ' + n for n in notices]
    lines += [
             'import logic;', 'import bool;', 'import nat;', 'import int;', 'import bitvec;', 'import bitvec_rotate;',
             'import bitvec_div;', 'import bitvec_count;', 'import pair;', 'import list;', 'import option;', 'import nat_map;', 'import omega;',
             'import derive;', 'import hol_prelude;', '']
    eq_closed = set()
    def close_eq(n):
        if n in eq_closed: return
        eq_closed.add(n)
        for d in T.datatype_deps(n): close_eq(d)
    for n in T.need_eq: close_eq(n)
    if extern:
        lines.insert(-1, 'import %s;' % extern)
    for n in closed:
        if extern and n.split('$', 1)[0] not in thys: continue
        lines.append(T.emit_datatype(n))
        if n in eq_closed:
            lines.append('generate decidable_eq(%s);' % T.tyname(n))
    lines.append('')
    lines.extend(emitted[c] for c in order)
    open(out, 'w').write('\n'.join(lines) + '\n')

    reasons = collections.Counter()
    for c, why in failed.items():
        reasons['depends on …' if why.startswith('depends on') else why] += 1
    summary = dict(functions=len(T.fns), wanted=len(wanted), emitted=len(order) - len(stubbed), failed=len(failed),
                   stubbed={c.split('$', 1)[1]: w for c, w in stubbed.items()},
                   overridden=sorted(c for c in overrides if c in emitted),
                   datatypes=len(T.datatypes), datatypes_emitted=len(closed), datatype_failures=dt_failed,
                   other_definitions=collections.Counter(w for _, w in T.other),
                   arb_sites=sorted(set(x.split('$', 1)[1] for x in T.arb_sites if x)),
                   reasons=reasons.most_common(), failures={c.split('$', 1)[1]: w for c, w in failed.items()},
                   emitted_names=[c.split('$', 1)[1] for c in order])
    if report:
        json.dump(summary, open(report, 'w'), indent=1, default=dict)
    print('functions %d, wanted %d, emitted %d, stubbed %d, failed %d; datatypes %d (emitted %d)' %
          (len(T.fns), len(wanted), len(order) - len(stubbed), len(stubbed), len(failed), len(T.datatypes), len(closed)))
    for c, w in stubbed.items(): reasons['stub: ' + w] += 1
    for why, n in reasons.most_common(40):
        print('  %4d  %s' % (n, why))

    # What is left out has to be listed (hints.json, left_out), so that an upstream bump which adds a
    # construct the mapping lacks stops here and does not quietly write a smaller module.
    listed = hints.get('left_out', {})
    missing = dict(failed); missing.update(dt_failed)
    unlisted = sorted(c for c in missing if c not in listed)
    stale = sorted(c for c in listed if c not in missing and (c in emitted or c in closed))
    for c in unlisted: print('left out and not listed in left_out: %s (%s)' % (c, missing[c]), file=sys.stderr)
    for c in stale: print('listed in left_out, and it translates: %s' % c, file=sys.stderr)
    if (unlisted or stale) and not stub and only is None: raise SystemExit(1)

if __name__ == '__main__':
    main()
