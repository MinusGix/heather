/* Call twice through the public header. Compare the value with that
   header, the terminating byte, and the two returned pointers. */
#include <stdio.h>
#include <string.h>
#ifdef USE_LIBUV
#include <uv.h>
#define AS_TEXT(n) STRINGIFY(n)
#define STRINGIFY(n) #n
#define VERSION AS_TEXT(UV_VERSION_MAJOR) "." AS_TEXT(UV_VERSION_MINOR) "." AS_TEXT(UV_VERSION_PATCH)
#define GET_VERSION uv_version_string
#else
#include <zlib.h>
#define VERSION ZLIB_VERSION
#define GET_VERSION zlibVersion
#endif

int main(void) {
    const char *s = GET_VERSION();
    if (s == NULL || strcmp(s, VERSION) != 0 || s != GET_VERSION())
        return 1;
#ifdef USE_LIBUV
    if (uv_version() != UV_VERSION_HEX || !UV_VERSION_IS_RELEASE)
        return 2;
    printf("%s %06x\n", s, uv_version());
#else
    puts(s);
#endif
    return 0;
}
