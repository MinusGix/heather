#include "matchers.h"
#include <re2/re2.h>
#include <re2/stringpiece.h>
#include "../measure.h"
#include <random>

using std::string;

// RE2's greedy match agrees with longest prefix for this particular identifier.
static uint64_t prefix(const RE2 &id, const string &s) {
    re2::StringPiece hit;
    return id.Match(s, 0, s.size(), RE2::ANCHOR_START, &hit, 1) ? hit.size() + 1 : 0;
}

int main() {
    RE2 id("[a-z_][a-z0-9_]*"), hex("[0-9a-f]+"), ref("refs/(heads|tags)/[a-z0-9_/]+");
    check(id.ok() && hex.ok() && ref.ok(), "RE2 compilation", 0);
    auto verify = [&](const string &s) {
        auto p = bytes(s);
        size_t n = s.size();
        auto full = RE2::FullMatch(s, id);
        auto scan = prefix(id, s);
        check(ident_run(p, n) == full && ident_generic(p, n) == full && ident_generic_stop(p, n) == full, "ident", n);
        check(ident_scan(p, n) == scan && fast_scan(p, n) == scan && ident_generic_scan(p, n) == scan, "scan", n);
        check(hex_run(p, n) == RE2::FullMatch(s, hex), "hex", n);
        check(refname_run(p, n) == RE2::FullMatch(s, ref) && refname_stop(p, n) == refname_run(p, n), "refname", n);
    };
    for (int i = 0; i < 256; ++i) {
        string byte(1, static_cast<char>(i));
        verify(byte);
        verify("_" + byte);
    }
    verify("refs/tags/x_0");
    std::mt19937 rnd(42);
    for (int i = 0; i < 20000; ++i) {
        string s = i % 2 ? "refs/heads/" : "";
        for (int j = rnd() % 64; j > 0; --j) s += "abcde0_79/x!-A"[rnd() % 14];
        verify(s);
    }

    header();
    for (size_t n : {16, 64, 1024, 65536, 1048576}) {
        string valid(n, 'a');
        for (size_t i = 1; i < n; ++i) valid[i] = "abcde0123456789f"[rnd() % 16];
        for (string test : {"valid", "first_bad", "last_bad", "prefix8"}) {
            string s = valid;
            if (test == "first_bad") s[0] = '!';
            if (test == "last_bad") s.back() = '!';
            if (test == "prefix8") s[8] = '!';
            verify(s);
            auto p = bytes(s);
            if (test == "prefix8") {
                measure(test, "embedded", n, [&]{ return ident_scan(p, n); }, false);
                measure(test, "generic stop", n, [&]{ return ident_generic_scan(p, n); }, false);
                measure(test, "handwritten", n, [&]{ return fast_scan(p, n); }, false);
                measure(test, "RE2", n, [&]{ return prefix(id, s); }, false);
            } else {
                bool throughput = test != "first_bad";
                measure(test, "embedded", n, [&]{ return ident_run(p, n); }, throughput);
                measure(test, "generic", n, [&]{ return ident_generic(p, n); }, throughput);
                measure(test, "generic stop", n, [&]{ return ident_generic_stop(p, n); }, throughput);
                measure(test, "handwritten", n, [&]{ return fast_scan(p, n) == n + 1; }, throughput);
                measure(test, "RE2", n, [&]{ return RE2::FullMatch(s, id); }, throughput);
            }
        }
        measure("hex", "embedded", n, [&]{ return hex_run(bytes(valid), n); });
        measure("hex", "RE2", n, [&]{ return RE2::FullMatch(valid, hex); });
        valid.replace(0, 11, "refs/heads/");
        verify(valid);
        measure("ref", "generic", n, [&]{ return refname_run(bytes(valid), n); });
        measure("ref", "generic stop", n, [&]{ return refname_stop(bytes(valid), n); });
        measure("ref", "RE2", n, [&]{ return RE2::FullMatch(valid, ref); });
    }
}
