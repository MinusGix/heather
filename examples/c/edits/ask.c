// One caller per target, linked to each of the three exact objects.
// Enumerate all strings of length 0..5 over three bytes and every needle.
// Put the needle just beyond the prefix as well.
#include <stdint.h>
#include <stdio.h>
#include <string.h>

size_t find_byte(const uint8_t *, size_t, uint8_t);

int main(void) {
    const uint8_t alphabet[] = {0, 65, 255};
    uint8_t xs[6];
    unsigned int calls = 0, wrong_first = 0, wrong_length = 0;
    unsigned int strings = 1;
    for (size_t n = 0; n <= 5; ++n, strings *= 3) {
        for (unsigned int word = 0; word < strings; ++word) {
            unsigned int code = word;
            for (size_t i = 0; i < n; ++i, code /= 3)
                xs[i] = alphabet[code % 3];
            for (unsigned int c = 0; c < 256; ++c) {
                xs[n] = (uint8_t)c;
                const uint8_t *hit = memchr(xs, (int)c, n);
                size_t first = hit ? (size_t)(hit - xs) : n;
                size_t observed = find_byte(xs, n, (uint8_t)c);
                ++calls;
                wrong_first += observed != first;
                wrong_length += observed != n;
            }
        }
    }
    // There is no minimum array size in the prototype. Both calls
    // below stop before a missing byte could be accessed.
    const uint8_t early[] = {65, 0, 255};
    size_t empty = find_byte(NULL, 0, 65);
    size_t short_input = find_byte(early, SIZE_MAX, 255);
    printf("%u %u %u %zu %zu\n", calls, wrong_first, wrong_length, empty, short_input);
    return 0;
}
