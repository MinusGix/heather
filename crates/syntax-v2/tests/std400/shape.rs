//! Compare reachable syntax by value. Printing e.g. if let as match changes
//! arena and interning order, so follow IDs and discard only source locations.
use heather_syntax_v2::*;

pub fn snapshot(ast: &Ast<'_>) -> Vec<String> {
    let mut out = Vec::new();
    ast.roots.visit(ast, &mut out);
    out.push(ast.defaults.len().to_string());
    ast.selections.visit(ast, &mut out);
    ast.equations.visit(ast, &mut out);
    ast.syntax.visit(ast, &mut out);
    out
}

trait Visit {
    fn visit(&self, ast: &Ast<'_>, out: &mut Vec<String>);
}

impl<T: Visit> Visit for Node<T> {
    fn visit(&self, ast: &Ast<'_>, out: &mut Vec<String>) { self.kind.visit(ast, out); }
}

impl<T: Visit> Visit for Vec<T> {
    fn visit(&self, ast: &Ast<'_>, out: &mut Vec<String>) {
        out.push(self.len().to_string());
        for x in self { x.visit(ast, out); }
    }
}

impl<T: Visit> Visit for Option<T> {
    fn visit(&self, ast: &Ast<'_>, out: &mut Vec<String>) {
        out.push(self.is_some().to_string());
        if let Some(x) = self { x.visit(ast, out); }
    }
}

macro_rules! visit {
    ($ty:ty, |$x:ident, $ast:ident, $out:ident| $body:expr) => {
        impl Visit for $ty {
            fn visit(&$x, $ast: &Ast<'_>, $out: &mut Vec<String>) { $body }
        }
    };
}

visit!(SymId, |self, ast, out| out.push(ast[*self].to_owned()));
visit!(ExprId, |self, ast, out| ast[*self].visit(ast, out));
visit!(StmtId, |self, ast, out| ast[*self].visit(ast, out));
visit!(DeclId, |self, ast, out| ast[*self].visit(ast, out));
visit!(PatId, |self, ast, out| ast[*self].visit(ast, out));

impl<A: Visit, B: Visit> Visit for (A, B) {
    fn visit(&self, ast: &Ast<'_>, out: &mut Vec<String>) {
        self.0.visit(ast, out);
        self.1.visit(ast, out);
    }
}

macro_rules! leaves {
    ($($ty:ty),*) => { $(visit!($ty, |self, _ast, out| out.push(format!("{self:?}")));)* };
}
leaves!(bool, Mode, Binary, Unary, Binding);

macro_rules! fields {
    ($ty:ty, $($field:ident),+) => {
        visit!($ty, |self, ast, out| { $(self.$field.visit(ast, out);)+ });
    };
}
// Emit an optional default at each slot in traversal order. Equal types
// in different slots have distinct IDs, which need not survive printing.
fn visit_default(key: ExprId, ast: &Ast<'_>, out: &mut Vec<String>) {
    ast.defaults.iter().find(|(id, _)| *id == key).map(|&(_, value)| value).visit(ast, out);
}

fields!(Decl, public, instance, item);
fields!(Header, name, universes, params);
visit!(Param, |self, ast, out| {
    self.generic.visit(ast, out);
    self.braced.visit(ast, out);
    self.mode.visit(ast, out);
    self.name.visit(ast, out);
    self.ty.visit(ast, out);
    visit_default(self.ty, ast, out);
});
fields!(Ctor, name, params, result);
visit!(Field, |self, ast, out| {
    self.name.visit(ast, out);
    self.value.visit(ast, out);
    visit_default(self.value, ast, out);
});
fields!(Arg, name, value);
fields!(Arm, pat, ih, body);
fields!(Fill, name, ty, value);

macro_rules! variants {
    ($ty:ident, $($variant:ident $(($($arg:ident),+))? $({$($field:ident),+})?),+ $(,)?) => {
        visit!($ty, |self, ast, out| {
            match self {
                $(Self::$variant $(($($arg),+))? $({$($field),+})? => {
                    out.push(stringify!($variant).to_owned());
                    $($( $arg.visit(ast, out); )+)?
                    $($( $field.visit(ast, out); )+)?
                })+
                #[allow(unreachable_patterns)]
                _ => panic!("unhandled syntax: {self:?}"),
            }
        });
    };
}

variants!(Item, Import(p), Register(n, p), LinkedDesignation(n, p), Fn(h, t, b), Theorem(h, t, b), Axiom(h, t), Inductive(h, t, c),
    Struct(h, t, f), Coinductive(h, t, f), Namespace(n, d), Mutual(d));
variants!(Expr, Path(p), Nat(n), Str(s), Hole(n), InferredSort, Ranged(e), Within(e), Sort(e), Group(e),
    Tuple(es), Lambda(ps, b), Unary(op, x), Binary(op, l, r), Generic(f, args, scoped),
    Call(f, args), Universes(f, us), Project(x, n), Try(x), If {cond, capture, yes, no},
    Format(parts, end), Match(x, ns, m, arms), Corec {target, init, fields}, Block(ss, e), By(e));
variants!(Stmt, Bind {binding, name, ty, value}, Assign(l, r), Return(e), While(c, b),
    For {iter, capture, body}, Defer(s), Eval(e));
variants!(Pattern, Wild, Nat(n), Path(p, args), Tuple(ps), Field(n, p), Rest);
variants!(ResourceParam, Steady, Merge(p), Unpin, Forward);
variants!(ResourceReturn, Split(p), Pin(t), Forward(p));
variants!(Surface, GeneratorCall(d), CompoundAssign(s, n),
    ListPattern(p, t), BracedPattern(p),
    HaveParts(e), QuestionHole(e),
    Receiver(n), Extends(d, ps),
    NamedTuple(e, ps), Character(e), BorrowMut(e), ImplicitUnit(d), Record(d),
    Induction(e), PrefixCapture(e),
    Goal(e, n), Fills(e, fs),
    Generate(d), Index(e), Range(e, n, c), Over(e, n), Each(e, b), NotIn(e), Sign(e), LoopMeasure(s, e),
    Modifier(d, n), Class(d, fs), Prop(d), Linear(d), PropField(n), ParamResource(e, r), ReturnResource(d, r),
    OpaqueFn(d), ExternFn(d, a, s), Instance(d), Section(d, ps), Definition(d),
    Decreases(d, e), BindingMatch(e), Action(v, x), RunFirst(s, last), Calculation(e),
    Qualifier(n, p), Signature(n), Alias(x, y), Brackets(n));
