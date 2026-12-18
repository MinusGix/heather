// rebar KLV runner for three precompiled, whole-line ASCII languages.
#include "matchers.h"
#include <re2/re2.h>
#include <re2/stringpiece.h>
#include <charconv>
#include <chrono>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using std::string;
using std::string_view;
using Clock = std::chrono::steady_clock;
using Nanos = std::chrono::nanoseconds;

static size_t number(string_view text) {
    size_t n;
    auto end = text.data() + text.size();
    auto result = std::from_chars(text.data(), end, n);
    if (result.ec != std::errc() || result.ptr != end)
        throw std::runtime_error("invalid KLV number");
    return n;
}

static std::map<string, string> read_config() {
    std::map<string, string> config;
    string key, len;
    while (std::cin.peek() != EOF) {
        if (!std::getline(std::cin, key, ':') || !std::getline(std::cin, len, ':'))
            throw std::runtime_error("invalid KLV header");
        string value(number(len), '\0');
        if (!std::cin.read(value.data(), value.size()) || std::cin.get() != '\n')
            throw std::runtime_error("invalid KLV value");
        if (!config.emplace(key, std::move(value)).second)
            throw std::runtime_error("duplicate key or multiple patterns");
    }
    return config;
}

template<class Match>
static size_t grep(string_view text, Match match) {
    size_t count = 0;
    while (!text.empty()) {
        size_t end = text.find('\n');
        auto line = text.substr(0, end);
        if (!line.empty() && line.back() == '\r') line.remove_suffix(1);
        count += match(line);
        if (end == string_view::npos) break;
        text.remove_prefix(end + 1);
    }
    return count;
}

int main(int argc, char **argv) try {
    auto cfg = read_config();
    if (argc != 2 || cfg.at("model") != "grep" || cfg.at("unicode") != "false" ||
        cfg.at("case-insensitive") != "false")
        throw std::runtime_error("expected case-sensitive, byte-mode grep");
    string engine = argv[1];
    const auto &pattern = cfg.at("pattern");
    const auto &input = cfg.at("haystack");
    auto matcher = ident_generic;
    if (pattern == "^[a-z_][a-z0-9_]*$") {
        if (engine == "embedded") matcher = ident_run;
    } else if (pattern == "^[0-9a-f]+$" && engine != "generic") {
        matcher = hex_run;
    } else if (pattern == "^refs/(heads|tags)/[a-z0-9_/]+$" && engine != "embedded") {
        matcher = refname_run;
    } else {
        throw std::runtime_error("pattern unavailable for this engine");
    }
    bool use_re2 = engine == "re2";
    if (!use_re2 && engine != "embedded" && engine != "generic")
        throw std::runtime_error("unknown engine");
    RE2::Options opts;
    opts.set_encoding(RE2::Options::EncodingLatin1);
    RE2 re(pattern, opts);
    if (!re.ok()) throw std::runtime_error(re.error());

    auto phase = [&](bool warmup) {
        string key = warmup ? "max-warmup-" : "max-";
        auto limit = Nanos(number(cfg.at(key + "time")));
        auto iters = number(cfg.at(key + "iters"));
        std::vector<std::pair<long long, size_t>> samples;
        auto start = Clock::now();
        for (size_t i = 0; i < iters; ++i) {
            auto before = Clock::now();
            auto count = use_re2
                ? grep(input, [&](string_view s) {
                      return RE2::FullMatch(re2::StringPiece(s.data(), s.size()), re);
                  })
                : grep(input, [&](string_view s) { return matcher(bytes(s), s.size()); });
            auto end = Clock::now();
            samples.emplace_back(std::chrono::duration_cast<Nanos>(end - before).count(), count);
            if (end - start >= limit) break;
        }
        if (!warmup)
            for (auto [ns, count] : samples) std::cout << ns << ',' << count << '\n';
    };
    phase(true);
    phase(false);
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
