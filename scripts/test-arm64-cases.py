#!/usr/bin/env python3
"""Tests scripts/arm64: answers worked out by hand from Arm's manual, and errors that it has to find."""
import copy
import os
import platform
import random
import shutil
import sys
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "arm64"))
import cases
import forms

START, END = cases.START, cases.END
A = END - cases.WINDOW          # byte number i from here on is i % 256
SP = A + 512
MIN, MAX = 1 << 63, (1 << 63) - 1

# The instruction, the registers and the flags before it, and everything that is different after it.
# Registers that aren't named are 0, and pc is START + 4 where it isn't named.
BY_HAND = [
    ("adds x0, x1, x2", {1: MAX, 2: 1}, "", {"x0": MIN, "flags": "NV"}),
    ("adcs x4, x1, x2", {1: -1, 2: 0, 4: 7}, "C", {"x4": 0, "flags": "ZC"}),
    ("subs w0, w1, w2", {1: 0xFFFFFFFF00000000, 2: 1}, "", {"x0": 0xFFFFFFFF, "flags": "N"}),
    ("subs x0, x1, x1", {0: 7, 1: 5}, "", {"x0": 0, "flags": "ZC"}),
    ("sbc x0, x1, x2", {1: 5, 2: 3}, "", {"x0": 1}),
    ("sbcs x0, x1, x2", {}, "", {"x0": -1, "flags": "N"}),
    ("add x0, sp, w1, sxtb #2", {1: 0x80}, "", {"x0": SP - 512}),
    ("add w0, w1, #1", {0: 7, 1: -1}, "", {"x0": 0}),
    ("and x0, x1, x2, ror #4", {1: -1, 2: 0x1F}, "", {"x0": 0xF000000000000001}),
    ("bics x0, x1, x2", {0: 7, 1: 0xFF, 2: 0xFF}, "CV", {"x0": 0, "flags": "Z"}),
    ("movn w0, #0, lsl #0", {}, "", {"x0": 0xFFFFFFFF}),
    ("movk x0, #0x1234, lsl #16", {0: -1}, "", {"x0": 0xFFFFFFFF1234FFFF}),
    ("lslv x0, x1, x2", {1: 1, 2: 65}, "", {"x0": 2}),
    ("asrv w0, w1, w2", {1: 0x80000000, 2: 63}, "", {"x0": 0xFFFFFFFF}),
    ("sbfm x0, x1, #4, #11", {1: 0xFF0}, "", {"x0": -1}),
    ("ubfm x0, x1, #60, #3", {1: 0xFF}, "", {"x0": 0xF0}),
    ("bfm x0, x1, #8, #15", {0: -1, 1: 0x1200}, "", {"x0": -1 - 0xFF + 0x12}),
    ("extr x0, x1, x2, #8", {1: 0xAB, 2: 0x100}, "", {"x0": 0xAB00000000000001}),
    ("madd w0, w1, w2, w3", {1: 0x10000, 2: 0x10000, 3: 5}, "", {"x0": 5}),
    ("msub x0, x1, x2, x3", {1: 3, 2: 7, 3: 100}, "", {"x0": 79}),
    ("smaddl x0, w1, w2, x3", {1: 0xFFFFFFFF, 2: 2, 3: 10}, "", {"x0": 8}),
    ("umulh x0, x1, x2", {1: -1, 2: -1}, "", {"x0": -2}),
    ("smulh x0, x1, x2", {0: 9, 1: -1, 2: -1}, "", {"x0": 0}),
    ("sdiv x0, x1, x2", {1: -7, 2: 2}, "", {"x0": -3}),
    ("sdiv x0, x1, x2", {1: MIN, 2: -1}, "", {"x0": MIN}),
    ("udiv x0, x1, x2", {0: 9, 1: 5, 2: 0}, "", {"x0": 0}),
    ("csneg x0, x1, x2, eq", {1: 4, 2: 5}, "", {"x0": -5}),
    ("csinc w0, w1, wzr, ne", {1: 4}, "Z", {"x0": 1}),
    ("ccmp x1, x2, #5, eq", {}, "N", {"flags": "ZV"}),
    ("ccmn x1, #1, #0, al", {1: -1}, "", {"flags": "ZC"}),
    ("clz w0, w1", {1: 1}, "", {"x0": 31}),
    ("cls x0, x1", {1: -1}, "", {"x0": 63}),
    ("rbit x0, x1", {1: 1}, "", {"x0": MIN}),
    ("rev x0, x1", {1: 0x0102030405060708}, "", {"x0": 0x0807060504030201}),
    ("rev32 x0, x1", {1: 0x0102030405060708}, "", {"x0": 0x0403020108070605}),
    ("rev16 w0, w1", {1: 0x01020304}, "", {"x0": 0x02010403}),
    ("adr x0, .-1", {}, "", {"x0": START - 1}),
    ("adrp x0, .+4096", {}, "", {"x0": START // 4096 * 4096 + 4096}),
    ("ldr x0, [x1, #8]", {1: A}, "", {"x0": 0x0F0E0D0C0B0A0908}),
    ("ldr x0, [x1]", {1: A + (0xAB << 56)}, "", {"x0": 0x0706050403020100}),
    ("ldrsb w0, [x1, #128]", {1: A}, "", {"x0": 0xFFFFFF80}),
    ("ldrsb x0, [x1], #-1", {1: A + 128}, "", {"x0": -128, "x1": A + 127}),
    ("ldrsw x0, [x1, w2, sxtw #2]", {1: A + 0xF4, 2: 0xFFFFFFFF}, "", {"x0": 0xFFFFFFFFF3F2F1F0}),
    ("ldp w0, w2, [x1, #-8]!", {1: A + 8}, "", {"x0": 0x03020100, "x2": 0x07060504, "x1": A}),
    ("stp x0, xzr, [sp, #-16]!", {0: 0x1122334455667788}, "", {"sp": SP - 16, "memory": {f"{SP - 16:x}": "8877665544332211" + "00" * 8}}),
    ("strh w0, [x1]", {0: 0xAAAABBBB, 1: A}, "", {"memory": {f"{A:x}": "bbbb"}}),
    ("ldr x0, [x1], #8", {1: END - 4}, "", {"pc": START, "signal": 11}),
    ("b.lt .+64", {}, "N", {"pc": START + 64}),
    ("b.hi .+64", {}, "ZC", {}),
    ("cbz w0, .+8", {0: 1 << 32}, "", {"pc": START + 8}),
    ("tbnz x0, #63, .-4", {0: MIN}, "", {"pc": START - 4}),
    ("bl .-8", {}, "", {"pc": START - 8, "x30": START + 4}),
    ("blr x30", {30: START + 0x100}, "", {"pc": START + 0x100, "x30": START + 4}),
    ("ret x5", {5: START + 2}, "", {"pc": START + 2, "signal": 7}),
]


def flags(text):
    return sum(8 >> "NZCV".index(name) for name in text)


def missing():
    here = platform.machine() == "aarch64"
    return [t for t in ([] if here else ["qemu-aarch64"]) + (["as"] if here else ["aarch64-linux-gnu-as"]) if not shutil.which(t)]


class Cases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.by = cases.runner()
        cls.some = cases.make(3000, 1)
        cases.run(cls.some, cls.by)

    def test_answers_worked_out_by_hand(self):
        codes = cases.encode([text for text, *_ in BY_HAND])
        some = [{"text": text, "code": code, "before": {"x": [x.get(i, 0) % cases.TOP for i in range(31)], "sp": SP, "flags": flags(before),
                                                       "fpsr": 0, "memory": [1, 0], "vectors": [1, 0]}}
                for code, (text, x, before, _) in zip(codes, BY_HAND)]
        cases.run(some, self.by)
        for case, (text, _, _, after) in zip(some, BY_HAND):
            wanted = {"pc": START + 4, **{k: flags(v) if k == "flags" else v % cases.TOP if isinstance(v, int) else v for k, v in after.items()}}
            with self.subTest(text):
                self.assertEqual(cases.judged(case), wanted)
                self.assertEqual(cases.laws(case), [])

    def test_every_form_runs_and_changes_only_what_it_names(self):
        self.assertEqual([(cases.describe(c), wrong) for c in self.some if (wrong := cases.laws(c))], [])
        ran = {forms.name(c["text"]) for c in self.some if c["after"] and "signal" not in c["after"]}
        self.assertEqual({forms.name(c["text"]) for c in self.some} - ran, set())

    def test_the_same_seed_makes_the_same_cases(self):
        self.assertEqual(cases.make(300, 5), cases.make(300, 5))

    def test_a_file_keeps_everything(self):
        path = os.path.join(self.enterContext(cases.tempfile.TemporaryDirectory()), "cases.json.gz")
        cases.save(path, "someone", self.some)
        self.assertEqual(cases.load(path), ("someone", self.some))

    def test_one_wrong_thing_in_an_answer_is_a_difference(self):
        rng = random.Random(1)
        answered = [c for c in self.some if c["after"]]
        spoiled = copy.deepcopy(answered)
        for case in spoiled:
            before, after = case["before"], case["after"]
            what = rng.choice(["pc", "flags", "sp", "v7", "memory", *(f"x{i}" for i in range(31))])
            if what == "memory" and "signal" not in after:
                after["memory"] = {**after.get("memory", {}), f"{A + 1000:x}": "5a5a5a"}
            elif what == "v7":
                after["v7"] = "00" * 16
            else:
                what = "pc" if what == "memory" else what
                old = before["x"][int(what[1:])] if what[0] == "x" else before.get(what)
                after[what] = after.get(what, old) ^ 1 << rng.randrange(4 if what == "flags" else 64)
        self.assertEqual(len(cases.differences(answered, spoiled)), len(answered))
        self.assertEqual(cases.differences(answered, answered), [])

    def test_changes_that_an_instruction_does_not_name_are_found(self):
        for case in self.some:
            if not case["after"]:
                continue
            named = {"x" + r[1:] for r in forms.writes(case["text"]) if r[0] in "xw"}
            for key in (f"x{next(i for i in range(31) if f'x{i}' not in named)}", "v3", "fpsr", "elsewhere"):
                wrong = {**case, "after": {**case["after"], key: 1}}
                self.assertTrue(cases.laws(wrong), f"{key} in {case['text']}")


if __name__ == "__main__":
    if without := missing():
        print(f"SKIPPED: the tests of scripts/arm64 need {' and '.join(without)}. On Ubuntu: apt install qemu-user binutils-aarch64-linux-gnu")
        sys.exit()
    unittest.main()
