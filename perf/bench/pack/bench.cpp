// Only consumes the local, checked stream records from corpus.py on x86-64.
#include "../measure.h"
#include <libdeflate.h>
#include <zlib.h>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <vector>

extern "C" {
#include "../kernels/kernels.h"
}

using Buffer = std::vector<uint8_t>;
struct Stream {
    Buffer data;
    uint32_t size;
};

static void compare(const std::string &name, const char *path) {
    std::ifstream file(path, std::ios::binary);
    std::vector<Stream> streams;
    uint32_t n, size;
    size_t compressed = 0, expanded = 0, largest = 0;
    while (file.peek() != EOF) {
        check(file.read(reinterpret_cast<char *>(&n), 4) &&
              file.read(reinterpret_cast<char *>(&size), 4), "record header", compressed);
        auto &data = streams.emplace_back(Stream{Buffer(n), size}).data;
        check(bool(file.read(reinterpret_cast<char *>(data.data()), n)), "stream", n);
        compressed += n;
        expanded += size;
        largest = std::max(largest, size_t(size));
    }
    check(compressed && expanded && file.eof(), path, compressed);

    uint32_t table[256];
    opt_crc_table(table, 256);
    auto reuse = [&](const uint8_t *p, size_t len) {
        return ~opt_crc_update(table, 256, p, len, ~uint32_t(0));
    };
    auto *decoder = libdeflate_alloc_decompressor();
    check(decoder, "libdeflate allocation", 0);
    Buffer a(largest), b(largest);
    auto inflate_z = [&](const Stream &s) {
        uLongf written = a.size();
        check(uncompress(a.data(), &written, s.data.data(), s.data.size()) == Z_OK &&
              written == s.size, "zlib inflate", s.size);
        return written;
    };
    auto inflate_lib = [&](const Stream &s) {
        size_t read, written;
        check(libdeflate_zlib_decompress_ex(decoder, s.data.data(), s.data.size(),
              b.data(), b.size(), &read, &written) == LIBDEFLATE_SUCCESS &&
              read == s.data.size() && written == s.size, "libdeflate inflate", s.size);
        return written;
    };
    for (auto &s : streams) {
        auto p = s.data.data();
        auto len = s.data.size();
        auto crc = crc32_z(0, p, len);
        check(crc == opt_crc32(0, p, len) && crc == reuse(p, len) &&
              crc == libdeflate_crc32(0, p, len), "CRC", len);
        inflate_z(s);
        inflate_lib(s);
        check(std::memcmp(a.data(), b.data(), s.size) == 0, "inflate", s.size);
    }
    auto run = [&](const char *test, const char *engine, size_t bytes, auto op) {
        measure(name + "_" + test, engine, bytes, [&] {
            uint64_t sum = 0;
            for (auto &s : streams) sum += op(s);
            return sum;
        });
    };
    auto crc = [&](const char *engine, auto op) {
        run("crc", engine, compressed, [&](const Stream &s) {
            return op(s.data.data(), s.data.size());
        });
    };
    crc("rebuild", [](auto p, auto len) { return opt_crc32(0, p, len); });
    crc("reuse", reuse);
    crc("zlib", [](auto p, auto len) { return crc32_z(0, p, len); });
    crc("libdeflate", [](auto p, auto len) { return libdeflate_crc32(0, p, len); });
    run("inflate", "zlib", expanded, inflate_z);
    run("inflate", "libdeflate", expanded, inflate_lib);
    libdeflate_free_decompressor(decoder);
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    header();
    compare("snapshot", argv[1]);
    compare("history", argv[2]);
}
