/* Use the public entry point from an unmodified or relinked libuv.
 * The test driver constructs the text from known bytes. */
#include <stdio.h>
#include <string.h>
#include <uv.h>

int main(void) {
    static const char digits[] = "0123456789abcdef";
    char text[64];
    unsigned char buf[32];

    while (fgets(text, sizeof text, stdin) != NULL) {
        char *end = strchr(text, '\n');
        if (end == NULL) return 1;
        *end = '\0';
        memset(buf, 0xa5, sizeof buf);
        if (uv_inet_pton(AF_INET6, text, buf + 8) != 0) return 2;
        for (int i = 0; i < 8; ++i)
            if (buf[i] != 0xa5 || buf[i + 24] != 0xa5) return 3;
        char result[34];
        for (int i = 0; i < 16; ++i) {
            unsigned x = buf[i + 8];
            result[i * 2] = digits[x >> 4];
            result[i * 2 + 1] = digits[x & 15];
        }
        result[32] = '\n';
        result[33] = '\0';
        if (fputs(result, stdout) == EOF) return 4;
    }
    return ferror(stdin) || fflush(stdout) == EOF;
}
