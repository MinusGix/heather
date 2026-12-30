/* Run in a fresh temporary directory. Observe frames before the last
   connection closes and removes the WAL. The separate SQLite translation
   unit is the library's unchanged amalgamation. */
#include "sqlite3.h"
#include <stdio.h>
#include <string.h>

static int one(sqlite3 *db, const char *sql, const char *expected) {
    sqlite3_stmt *s = 0;
    int rc = sqlite3_prepare_v2(db, sql, -1, &s, 0);
    if (rc != SQLITE_OK) return 0;
    int row = sqlite3_step(s) == SQLITE_ROW;
    const unsigned char *v = row ? sqlite3_column_text(s, 0) : 0;
    int ok = v && !strcmp((const char *)v, expected) && sqlite3_step(s) == SQLITE_DONE;
    return sqlite3_finalize(s) == SQLITE_OK && ok;
}

static int frames(void) {
    unsigned char header[32], frame[24 + 4096];
    FILE *fp = fopen("example.db-wal", "rb");
    if (!fp) return 0;
    size_t n = fread(header, 1, sizeof header, fp);
    int ok = n == sizeof header && !memcmp(header + 8, "\0\0\x10\0", 4);
    unsigned count = 0;
    while (ok && (n = fread(frame, 1, sizeof frame, fp)) == sizeof frame) {
        printf("frame ");
        for (int i = 0; i != 8; ++i) printf("%02x", (unsigned)frame[i]);
        printf("\n");
        ++count;
    }
    ok = ok && count && n == 0 && feof(fp) && !ferror(fp);
    return fclose(fp) == 0 && ok;
}

static int exercise(sqlite3 *db) {
    const char *setup = "PRAGMA page_size=4096; PRAGMA auto_vacuum=NONE;";
    const char *sql = "CREATE TABLE items(n INTEGER); INSERT INTO items VALUES (42);";
    if (sqlite3_exec(db, setup, 0, 0, 0) != SQLITE_OK ||
        !one(db, "PRAGMA journal_mode=WAL", "wal") ||
        sqlite3_wal_autocheckpoint(db, 0) != SQLITE_OK ||
        sqlite3_exec(db, sql, 0, 0, 0) != SQLITE_OK ||
        sqlite3_changes(db) != 1 ||
        !one(db, "SELECT n FROM items", "42") ||
        !one(db, "PRAGMA page_count", "2")) return 0;
    return frames();
}

int main(void) {
    if (strcmp(sqlite3_libversion(), SQLITE_VERSION) ||
        strcmp(sqlite3_sourceid(), SQLITE_SOURCE_ID) ||
        sqlite3_libversion_number() != SQLITE_VERSION_NUMBER) return 1;
    printf("version %d threadsafe %d keywords %d\n", sqlite3_libversion_number(),
           sqlite3_threadsafe(), sqlite3_keyword_count());
    sqlite3 *db = 0;
    int ok = sqlite3_open("example.db", &db) == SQLITE_OK && exercise(db);
    if (!ok) fprintf(stderr, "SQLite exercise failed (%s)\n", sqlite3_errmsg(db));
    return sqlite3_close(db) == SQLITE_OK && ok ? 0 : 2;
}
