"""Translate the captured string, running UTF-16 offset and yield continuation."""
import re

from iterator_model import Plan
from references import Reader, bit


RESULTS = {"RequireObjectCoercible": "Unused", "ToString": "String", "CodePointAt": "PointInfo"}


def read(rule, *, earlier=False, reassign=False):
    r = Reader(rule)
    after = {}
    if earlier:
        obj = r.bind("? RequireObjectCoercible(*this* value)")
        convert = """let obj <- coercible_2025(vm, receiver);
        let text <- vm.to_string(symbol, digits, obj);"""
    else:
        obj = r.bind("the *this* value")
        r.expect(f"Perform ? RequireObjectCoercible({obj}).")
        convert = """let _ <- vm.require_object_coercible(receiver);
        let text <- vm.to_string(symbol, digits, receiver);"""
    after[1] = {obj: "Value"}
    if reassign:
        r.expect(f"Set {obj} to ? ToString({obj}).")
        text = obj
    else:
        text = r.bind(f"? ToString({obj})")
    after[r.index] = {text: "String"}
    closure = r.bind_between("Let ", f" be a new Abstract Closure with no parameters that captures {text} "
                             "and performs the following steps when called:")
    after[r.index] = {closure: "Closure0"}
    length = r.bind(f"the length of {text}", 1)
    position = r.bind("0", 1)
    after[r.index] = {position: "Index"}
    r.expect(f"Repeat, while {position} &lt; {length},", 1)
    cp = r.bind(f"CodePointAt({text}, {position})", 2)
    following = r.bind(f"{position} + {cp}.[[CodeUnitCount]]", 2)
    item = r.bind(f"the substring of {text} from {position} to {following}", 2)
    after[r.index] = {item: "String"}
    r.expect(f"Set {position} to {following}.", 2)
    flag, = r.match(re.escape(f"Perform ? GeneratorYield(CreateIteratorResultObject({item}, ")
                    + r"(\*(?:true|false)\*)\)\)\.", 2)
    r.expect("Return *undefined*." if earlier else "Return NormalCompletion(~unused~).", 1)
    r.expect(f'Return CreateIteratorFromClosure({closure}, *"%StringIteratorPrototype%"*, %StringIteratorPrototype%).')
    r.finish()
    end = "EndValue(Undefined)" if earlier else "UnusedResult"
    return Plan("""namespace Generator {
    fn string_step(text: JSString, position: ℕ) → Instruction<ℕ> {
        let len := text.value.len();
        if inside: position < len {
            let cp := UTF16::at_index(text, position, inside);
            let next := position + cp.count;
            let item := substring(text, position, next);
            YieldValue(Str(item), @flag, λ reply => match reply {
                Err(e) => Err(e),
                Ok(_) => Ok(next),
            })
        } else {
            End(Completion::normal(@end))
        }
    }

    fn string_body(text: JSString) → Code<ℕ> {
        Code::mk(0, string_step(text))
    }

    fn string_from<X>(text: JSString, proto: ℕ) → Eval<Heap<ℕ, X>, ℕ> {
        create(string_body(text), Some(JSString::ascii("%StringIteratorPrototype%")), proto, None)
    }

    fn string_iterator<X>(
        vm: Calls<Heap<ℕ, X>>,
        symbol: ℕ,
        digits: DecimalFormat,
        proto: ℕ,
        receiver: Value,
    ) → Eval<Heap<ℕ, X>, ℕ> {
        @convert
        string_from(text, proto)
    }
}""".replace("@flag", bit(flag)).replace("@end", end).replace("@convert", convert), after)


def compare(rule, *, earlier=False):
    reassign = not earlier and len(rule.steps) > 2 and rule.steps[2].startswith("1. Set ")
    code = read(rule, earlier=earlier, reassign=reassign).code
    candidate = re.sub(r"\b(string_(?:step|body|from|iterator))(?=[(<])", r"candidate_\1", code)
    if not earlier:
        return candidate + """

theorem string_iterator_agrees<X>(vm: Calls<Generator::Heap<ℕ, X>>, sym: ℕ, fmt: DecimalFormat, p: ℕ, x: Value):
    Generator::candidate_string_iterator(vm, sym, fmt, p, x) = Generator::string_iterator(vm, sym, fmt, p, x)
{
    Refl()
}"""
    # The two heaps store different closure code. Compare the receiver
    # conversion at the same continuation, then interpret either closure
    # at the same offset, frame and heap. Include completion and suspension.
    return candidate + """

namespace Generator {
    theorem string_iterator_2025<X>(
        vm: Calls<Heap<ℕ, X>>, sym: ℕ, fmt: DecimalFormat, p: ℕ, x: Value, s: Heap<ℕ, X>,
    ): candidate_string_iterator(vm, sym, fmt, p, x).run(s) =
        vm.require_object_coercible(x).bind(λ _ => vm.to_string(sym, fmt, x).bind(λ t =>
            create<ℕ, X>(candidate_string_body(t), Some(JSString::ascii("%StringIteratorPrototype%")), p, None))).run(s)
    {
        coercible_2025_agrees<Heap<ℕ, X>, ℕ>(vm, x,
            λ arg => vm.to_string(sym, fmt, arg).bind(λ t => candidate_string_from<X>(t, p)), s)
    }

    theorem string_capture_2025(t: JSString):
        candidate_string_body(t).capture = string_body(t).capture
    {
        Refl()
    }

    theorem string_step_2025<X>(c: Client<ℕ, X>, a: Activation<ℕ>, t: JSString, i: ℕ, s: Heap<ℕ, X>):
        c.run(a, candidate_string_body(t).step(i), s) = c.run(a, string_body(t).step(i), s)
    {
        have same: c.run(a, candidate_string_step(t, i), s) = c.run(a, string_step(t, i), s) := {
            rw(candidate_string_step, string_step);
            if h: i < t.value.len() { Refl() } else { Refl() }
        };
        same
    }

    theorem string_trace_2025<X>(
        c: Client<ℕ, X>, s: Heap<ℕ, X>, sym: ℕ, fmt: DecimalFormat, p: ℕ, t: JSString,
        ok: Ready(s),
    ): let n := Succ(UTF16::points(t.value).len());
        c.watch(candidate_string_iterator(c.vm(), sym, fmt, p, Str(t)), n, s)
            = c.watch(c.open_text(sym, fmt, p, t), n, s)
    {
        let make := candidate_string_iterator(c.vm(), sym, fmt, p, Str(t));
        let body := candidate_string_body(t);
        have made: make.run(s) = create<ℕ, X>(body, Some(c.method(StringIterator).brand), p, None).run(s) :=
            string_iterator_2025(c.vm(), sym, fmt, p, Str(t), s);
        have shape: Emits(t, body, EndValue(Undefined)) := ⟨Refl(), λ _ => Refl()⟩;
        have past := c.read_text(make, s, t, p, body, EndValue(Undefined), made, shape, ok);
        past.trans(c.string_trace(s, sym, fmt, p, t, ok).symm)
    }
}"""
