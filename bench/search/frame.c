/* A grep with exchangeable parts. This reads and prints, and something else searches. scripts/search-race calls it:
 *
 *   frame time FINDER MS WHAT FILE     search a file that is in memory already, again and again: lines, and cycles for a byte
 *   frame READING FINDER WHAT FILE     print the lines, as grep does
 *
 * FINDER is one of `finders` below, READING is map or the size of the pieces in KB, and WHAT a word or a pattern of `automata`. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include "../ticks.h"
#include "search.h" /* what `heather build` wrote */

static void stop(const char *why) { perror(why); exit(2); }

/* A line that was found, with its newline. */
struct line { size_t start, stop; };
/* What is looked for. */
static const uint8_t *word;
static size_t m;

/* # Tables
 * An automaton that reads one line, by number of the state. State 0 is the start. */
struct automaton { const char *pattern; uint64_t (*near)(const uint8_t *, uint64_t, uint64_t, uint64_t); int states; int (*step)(int, int); bool (*accepts)(int); const char *sure; /* a word that each match has in it */ };

/* A word: the state is how much of it stands here, and `m` that it was there. */
static int word_step(int s, int c) {
    if ((size_t)s == m) return s;
    for (int k = s + 1; k > 0; k--) if (word[k - 1] == c && !memcmp(word, word + s - (k - 1), k - 1)) return k;
    return 0;
}
static bool word_accepts(int s) { return (size_t)s == m; }

static bool digit(int c) { return c >= '0' && c <= '9'; }
static int number_step(int s, int c) { return s == 3 ? 3 : digit(c) ? (s == 2 ? 3 : 1) : c == '.' && s == 1 ? 2 : 0; }
static bool number_accepts(int s) { return s == 3; }

/* 0: a word may start here. 1 to 7: so many letters of `theorem`. 8: inside of another word. 9: it was there. */
static bool letter(int c) { return digit(c) || c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }
static int alone_step(int s, int c) { return s == 9 ? 9 : !letter(c) ? (s == 7 ? 9 : 0) : s < 7 && "theorem"[s] == c ? s + 1 : 8; }
static bool alone_accepts(int s) { return s == 7 || s == 9; }

static bool capital(int c) { return c >= 'A' && c <= 'Z'; }
static int code_step(int s, int c) { return s == 3 || (s == 2 && capital(c)) ? 3 : s == 1 && digit(c) ? 2 : capital(c); }

static const struct automaton automata[] = {{"[0-9]+\\.[0-9]+", near_number, 4, number_step, number_accepts, "."}, {"\\btheorem\\b", near_alone, 10, alone_step, alone_accepts, "theorem"},
    {"[A-Z][0-9][A-Z]", near_code, 4, code_step, number_accepts, NULL}};

static uint8_t class[256];
static uint16_t *next;
static size_t next_length, first_row;
static const char *sure;
/* The table of lib/std/text/regex/search.hthr: row 0 is "found", and a newline ends a line. Bytes that no state tells apart are one class. */
static void make_table(void) {
    struct automaton a = {NULL, NULL, (int)m + 1, word_step, word_accepts, (const char *)word};
    for (size_t i = 0; i < sizeof automata / sizeof *automata; i++) if (!strcmp((const char *)word, automata[i].pattern)) a = automata[i];
    int (*column)[256] = calloc(256, sizeof *column), width = 0;
    for (int c = 0; c < 256; c++) {
        for (int s = 0; s < a.states; s++) column[width][s] = c == '\n' ? (a.accepts(s) ? 0 : 1) : a.step(s, c) + 1;
        int k = 0;
        while (memcmp(column[k], column[width], a.states * sizeof(int))) k++;
        class[c] = k;
        width += k == width;
        if (width == 256) exit(3);
    }
    next_length = (a.states + 1) * width;
    next = calloc(next_length, sizeof *next);
    for (int s = 0; s < a.states; s++) for (int k = 0; k < width; k++) next[(s + 1) * width + k] = column[k][s] * width;
    first_row = width;
    sure = a.sure;
    free(column);
}

/* # Finders
 * Each gives the first line from `from` on. */
static bool heather_word(const uint8_t *text, size_t n, size_t from, struct line *l) {
    size_t left = n - from, at = find_word(word, m, text + from, left, m, left);
    if (at == left) return false;
    size_t place = from + at, end = place + find_in_lanes(text + place, n - place, n - place, '\n');
    *l = (struct line){back(text, n, from, place + 1), end == n ? n : end + 1};
    return true;
}

static bool heather_table(const uint8_t *text, size_t n, size_t from, struct line *l) {
    size_t end = table_line(class, 256, next, next_length, first_row, text, n, n, from);
    if (end == from) return false;
    *l = (struct line){back(text, n, from, end), end};
    return true;
}

/* With a loop of its own for the start of the table: table_from in parts.hthr. */
static uint8_t stays[256];
static void make_stays(void) { make_table(); for (int c = 0; c < 256; c++) stays[c] = next[first_row + class[c]] == first_row; }
static bool heather_skip(const uint8_t *text, size_t n, size_t from, struct line *l) {
    size_t end = table_from(stays, 256, class, 256, next, next_length, first_row, text, n, n, from);
    if (end == from) return false;
    *l = (struct line){back(text, n, from, end), end};
    return true;
}

/* A word that each match has in it, and the table only for the line around it: section 4 of docs/library/text-search-design.md. */
static bool heather_both(const uint8_t *text, size_t n, size_t from, struct line *l) {
    if (!sure) return heather_table(text, n, from, l);
    const uint8_t *w = (const uint8_t *)sure;
    size_t k = strlen(sure);
    for (size_t at = from; at < n; at = l->stop) {
        size_t left = n - at, found = find_word(w, k, text + at, left, k, left);
        if (found == left) return false;
        size_t place = at + found, end = place + find_in_lanes(text + place, n - place, n - place, '\n');
        *l = (struct line){back(text, n, at, place + 1), end == n ? n : end + 1};
        if (table_line(class, 256, next, next_length, first_row, text, n, l->stop, l->start) != l->start) return true;
    }
    return false;
}

/* Two letters of the pattern, and two short walks where both are right: near.hthr. */
static uint64_t (*near)(const uint8_t *, uint64_t, uint64_t, uint64_t);
static void find_automaton(void) {
    for (size_t i = 0; i < sizeof automata / sizeof *automata; i++) if (!strcmp((const char *)word, automata[i].pattern)) near = automata[i].near;
    if (!near) exit(3);
}
static bool heather_near(const uint8_t *text, size_t n, size_t from, struct line *l) {
    size_t at = near(text, n, n, from);
    if (at >= n) return false;
    size_t end = at + find_in_lanes(text + at, n - at, n - at, '\n');
    *l = (struct line){back(text, n, from, at + 1), end == n ? n : end + 1};
    return true;
}

/* The same loop in C, to see what the compiler has to do with it. */
static bool c_table(const uint8_t *text, size_t n, size_t from, struct line *l) {
    size_t row = first_row, i = from;
    while (i < n && row) row = next[row + class[text[i++]]];
    if (row && !(i > from && text[i - 1] != '\n' && !next[row + class['\n']])) return false;
    size_t start = i - 1;
    while (start > from && text[start - 1] != '\n') start--;
    *l = (struct line){start, i};
    return true;
}

/* And with the loop for the start, which GNU grep has too. */
static bool c_skip(const uint8_t *text, size_t n, size_t from, struct line *l) {
    size_t row = first_row, i = from;
    while (i < n && row) {
        if (row == first_row) { while (i < n && stays[text[i]]) i++; if (i == n) break; }
        row = next[row + class[text[i++]]];
    }
    if (row && !(i > from && text[i - 1] != '\n' && !next[row + class['\n']])) return false;
    size_t start = i - 1;
    while (start > from && text[start - 1] != '\n') start--;
    *l = (struct line){start, i};
    return true;
}

static bool around(const uint8_t *text, size_t n, size_t from, const uint8_t *at, struct line *l) {
    if (!at) return false;
    const uint8_t *before = memrchr(text + from, '\n', at - (text + from)), *after = memchr(at, '\n', text + n - at);
    *l = (struct line){before ? before + 1 - text : (ptrdiff_t)from, after ? after + 1 - text : (ptrdiff_t)n};
    return true;
}
static bool libc_word(const uint8_t *text, size_t n, size_t from, struct line *l) { return around(text, n, from, memmem(text + from, n - from, word, m), l); }

/* Only for the pattern of numbers, to see what it brings to look around the dot and not at the whole line. */
static bool c_near(const uint8_t *text, size_t n, size_t from, struct line *l) {
    for (size_t at = from; at < n; at++) {
        size_t left = n - at, found = find_word((const uint8_t *)".", 1, text + at, left, 1, left);
        if (found == left) return false;
        at += found;
        if (at > from && at + 1 < n && digit(text[at - 1]) && digit(text[at + 1])) return around(text, n, from, text + at, l);
    }
    return false;
}

/* rust/src/lib.rs, with the two crates that rg uses. */
void rust_word_is(const uint8_t *word, size_t m);
void rust_regex_is(const uint8_t *pattern, size_t m);
bool rust_word(const uint8_t *text, size_t n, size_t from, struct line *l);
bool rust_regex(const uint8_t *text, size_t n, size_t from, struct line *l);
static void rust_word_ready(void) { rust_word_is(word, m); }
static void rust_regex_ready(void) { rust_regex_is(word, m); }

static void nothing(void) {}
static const struct finder { const char *name; void (*ready)(void); bool (*find)(const uint8_t *, size_t, size_t, struct line *); } finders[] = {
    {"heather-word", nothing, heather_word}, {"heather-table", make_table, heather_table}, {"heather-near", find_automaton, heather_near}, {"heather-both", make_table, heather_both}, {"c-table", make_table, c_table}, {"heather-skip", make_stays, heather_skip}, {"c-skip", make_stays, c_skip}, {"c-near", nothing, c_near},
    {"libc-word", nothing, libc_word}, {"rust-word", rust_word_ready, rust_word}, {"rust-regex", rust_regex_ready, rust_regex}};

/* # Reading and printing */
static uint8_t out[1 << 16];
static size_t used;
static void flush(const uint8_t *p, size_t n) { while (n) { ssize_t k = write(1, p, n); if (k < 0) stop("write"); p += k; n -= k; } }
static void print(const uint8_t *p, size_t n) {
    if (n > sizeof out - used) { flush(out, used); used = 0; }
    if (n > sizeof out) { flush(p, n); return; }
    memcpy(out + used, p, n);
    used += n;
}
static bool search(const struct finder *f, const uint8_t *text, size_t n) {
    struct line l;
    bool some = false;
    for (size_t at = 0; at < n && f->find(text, n, at, &l); at = l.stop) { print(text + l.start, l.stop - l.start); some = true; }
    return some;
}

static size_t get(int fd, uint8_t *to, size_t n) {
    size_t all = 0;
    while (all < n) { ssize_t k = read(fd, to + all, n - all); if (k < 0) stop("read"); if (!k) break; all += k; }
    return all;
}

/* A piece of the file at a time. What stands behind its last newline moves to the front. The room grows for a line that is longer. */
static bool pieces(const struct finder *f, int fd, size_t size) {
    uint8_t *room = malloc(size);
    size_t kept = 0;
    bool some = false;
    for (;;) {
        size_t want = size - kept, got = get(fd, room + kept, want), n = kept + got;
        if (got < want) return search(f, room, n) || some;
        const uint8_t *last = memrchr(room, '\n', n);
        if (!last) { kept = n; if (!(room = realloc(room, size *= 2))) stop("realloc"); continue; }
        size_t whole = last + 1 - room;
        some |= search(f, room, whole);
        kept = n - whole;
        memmove(room, room + whole, kept);
    }
}

int main(int argc, char **argv) {
    bool timing = argc == 6 && !strcmp(argv[1], "time");
    if (argc != 5 && !timing) return 2;
    word = (const uint8_t *)argv[argc - 2];
    m = strlen(argv[argc - 2]);
    const struct finder *f = NULL;
    for (size_t i = 0; i < sizeof finders / sizeof *finders; i++) if (!strcmp(argv[2], finders[i].name)) f = &finders[i];
    int fd = open(argv[argc - 1], O_RDONLY);
    struct stat about;
    if (!f || !m || fd < 0 || fstat(fd, &about)) stop("what, or which file?");
    f->ready();
    size_t n = about.st_size;
    bool some = false;
    if (atoi(argv[1])) some = pieces(f, fd, (size_t)atoi(argv[1]) << 10);
    else if (!strcmp(argv[1], "map")) {
        uint8_t *text = n ? mmap(NULL, n, PROT_READ, MAP_PRIVATE, fd, 0) : NULL;
        if (text == MAP_FAILED) stop("mmap");
        some = search(f, text, n);
    } else {
        uint8_t *text = malloc(n + 1);
        n = get(fd, text, n);
        if (!timing) return 2;
        {
            uint64_t best = UINT64_MAX, lines = 0, sum = 0, begin = ticks(), before = chain(), limit = (uint64_t)(atof(argv[3]) * 2.1e6);
            for (int i = 0; i < 3 || ticks() - begin < limit; i++) {
                struct line l;
                uint64_t t = ticks();
                lines = sum = 0;
                for (size_t at = 0; at < n && f->find(text, n, at, &l); at = l.stop) { lines++; sum = sum * 31 + l.start * 3 + l.stop; }
                t = ticks() - t;
                if (t < best) best = t;
            }
            uint64_t after = chain();
            printf("lines %lu places %016lx cycles %.4f\n", lines, sum, best * 4096.0 / (before < after ? before : after) / (double)(n ? n : 1));
            return 0;
        }
    }
    flush(out, used);
    return !some;
}
