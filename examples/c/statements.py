"""Propose block and statement proofs for the grammar in source/grammar.hthr."""

from dataclasses import dataclass
import re

from expressions import BUILTIN, Reader
from k1 import require
from spelling import quote


@dataclass(frozen=True)
class Node:
    tree: str
    proof: str
    pending: bool = False  # an unmatched if can still take an else


@dataclass(frozen=True)
class Assignment:
    """Tokens of a scalar initializer or assignment, for proposing postconditions."""
    name: bytes
    operator: bytes
    rhs: tuple[bytes, ...]


def seq(items):
    tree = items[0].tree
    for item in items[1:]:
        tree = f"Command::seq({tree}, {item.tree})"
    return tree


def separated(items, end="end"):
    """Both parameter and call lists leave the closing token to the parent parser."""
    tail = f"Syntax::Further::{end}"
    for item in reversed(items[1:]):
        tail = f"Syntax::Argument::next({item.proof}, {tail})"
    return items[0].proof, tail


class Statements(Reader):
    def __init__(self, data, typedefs=()):
        super().__init__(data, typedefs)
        self.slots = []
        self.assignments = []

    def assigned(self, word, operator):
        first = self.pos
        x = self.complete() if operator == b"+=" else self.rhs()
        self.assignments.append(Assignment(word, operator, tuple(self.words[first:self.pos])))
        return x

    def rhs(self):
        if (self.peek(1) != b"(" or self.peek() == BUILTIN
                or not re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]*", self.peek())):
            x = self.complete()
            return Node(f"Rhs::pure({x.tree})", f"c_rhs({x.proof})")
        word, name = self.name()
        self.expect(b"(")
        args = []
        if not self.accept(b")"):
            while True:
                x = self.complete()
                args.append(Node(x.tree, f"Syntax::Argument::expression({x.proof})"))
                if not self.accept(b","):
                    break
            self.expect(b")")
            first, tail = separated(args)
            proof = f"Syntax::Argument::first({first}, {tail})"
        else:
            proof = "Syntax::Arguments::empty"
        trees = ", ".join(a.tree for a in args)
        return Node(f"Rhs::invoke({quote(word)}, [{trees}])", f"Syntax::Right::invoke({name}, {proof})")

    def declaration(self):
        start, items = self.pos, []
        width, ty = self.word_type()
        while True:
            word, name = self.name()
            self.expect(b"=")
            x = self.assigned(word, b"=")
            self.slots.append((word, width))
            items.append(Node(f"Command::declare({width}, {quote(word)}, {x.tree})",
                              f"Syntax::Argument::binding({width}, {name}, {x.proof})"))
            if not self.accept(b","):
                break
        self.expect(b";")
        first, tail = separated(items, "semi")
        tree = seq(items)
        proof = self.fact("decl", f"Syntax::Declaration(types, {self.span(start)}, {tree})",
                          f"by c_declare({ty}, {first}, {tail})")
        return Node(tree, proof)

    def update(self):
        word, name = self.name()
        t = quote(word)
        if self.accept(b"["):
            i = self.complete()
            self.expect(b"]")
            self.expect(b"=")
            x = self.complete()
            return Node(f"Command::store({t}, {i.tree}, {x.tree})",
                        f"Syntax::Update::store({name}, {i.proof}, {x.proof})")
        if self.accept(b"++"):
            return Node(f"Command::increment({t})", f"Syntax::Update::increment({name})")
        if self.accept(b"+="):
            x = self.assigned(word, b"+=")
            value = f'Raw::binary(b"+", Raw::variable({t}), {x.tree})'
            return Node(f"Command::assign({t}, Rhs::pure({value}))", f"Syntax::Update::add({name}, {x.proof})")
        self.expect(b"=")
        value = self.assigned(word, b"=")
        return Node(f"Command::assign({t}, {value.tree})", f"Syntax::Update::set({name}, {value.proof})")

    def returning(self):
        x = self.complete()
        if self.accept(b"?"):
            yes = self.complete()
            self.expect(b":")
            no = self.complete()
            self.expect(b";")
            return Node(f"Command::choose({x.tree}, Command::ret({yes.tree}), Command::ret({no.tree}))",
                        f"Syntax::Stmt::conditional({x.proof}, {yes.proof}, {no.proof})")
        self.expect(b";")
        return Node(f"Command::ret({x.tree})", f"Syntax::Stmt::ret({x.proof})")

    def branch(self):
        kind = self.take()
        self.expect(b"(")
        x = self.complete()
        self.expect(b")")
        yes = self.statement()
        if kind == b"while":
            return Node(f"Command::loop({x.tree}, {yes.tree})", f"Syntax::Stmt::loop({x.proof}, {yes.proof})",
                        yes.pending)
        if not self.accept(b"else"):
            return Node(f"Command::when({x.tree}, {yes.tree})", f"Syntax::Stmt::when({x.proof}, {yes.proof})", True)
        no = self.statement()
        return Node(f"Command::choose({x.tree}, {yes.tree}, {no.tree})",
                    f"c_else({x.proof}, {yes.proof}, {no.proof})", no.pending)

    def counted(self):
        self.expect(b"(")
        init = self.declaration()
        test = self.complete()
        self.expect(b";")
        step = self.update()
        self.expect(b")")
        body = self.statement()
        loop = f"Command::loop({test.tree}, Command::seq({body.tree}, {step.tree}))"
        return Node(f"Command::block(Command::seq({init.tree}, {loop}))",
                    f"Syntax::Stmt::counted({init.proof}, {test.proof}, {step.proof}, {body.proof})", body.pending)

    def statement(self):
        start = self.pos
        if self.peek() == b"{":
            block = self.block()
            x = Node(f"Command::block({block.tree})", f"{block.proof}.statement")
        elif self.accept(b"return"):
            x = self.returning()
        elif self.peek() in (b"if", b"while"):
            x = self.branch()
        elif self.accept(b"for"):
            x = self.counted()
        else:
            change = self.update()
            self.expect(b";")
            x = Node(change.tree, f"c_update({change.proof})")
        goal = f"Syntax::Stmt(types, {self.span(start)}, {x.tree}, {str(x.pending).lower()})"
        return Node(x.tree, self.fact("stmt", goal, x.proof), x.pending)

    def block(self):
        start, items = self.pos, []
        self.expect(b"{")
        while not self.accept(b"}"):
            if self.peek() in self.env or self.peek() == b"unsigned":
                d = self.declaration()
                items.append(Node(d.tree, f"{d.proof}.item"))
            else:
                st = self.statement()
                items.append(Node(st.tree, f"c_item({st.proof})"))
        require(items, "the grammar needs a nonempty block")
        tail = "Syntax::Tail::end(Refl())"
        for item in reversed(items[1:]):
            tail = f"Syntax::Item::prepend({item.proof}, {tail}, Refl())"
        tree = seq(items)
        proof = self.fact("block", f"Syntax::Block(types, {self.span(start)}, {tree})",
                          f"Syntax::Item::block({items[0].proof}, {tail})")
        return Node(tree, proof)
