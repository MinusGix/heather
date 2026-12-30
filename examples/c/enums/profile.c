/* Observe the full header in the same C mode used to compile compare.c. */
#include <stddef.h>
#include <stdio.h>
#include <uv.h>

int above(const uv_handle_t*, int);
int above_as_int(const uv_handle_t*, int);

#define COMPATIBLE_TYPE(x) _Generic((x), int: "int", unsigned int: "unsigned int", \
                                    unsigned char: "unsigned char", default: "other")

int main(void) {
    uv_handle_t h;
    int direct, cast;
    h.type = UV_TIMER;
    direct = above(&h, -1);
    cast = above_as_int(&h, -1);
    printf("libuv %d.%d.%d, handle size %u, alignment %u, type offset %u, width %u\n",
           UV_VERSION_MAJOR, UV_VERSION_MINOR, UV_VERSION_PATCH,
           (unsigned)sizeof(h), (unsigned)_Alignof(uv_handle_t),
           (unsigned)offsetof(uv_handle_t, type), (unsigned)sizeof(h.type));
    printf("compatible types of UV_TIMER, field, getter result = %s, %s, %s\n",
           COMPATIBLE_TYPE(UV_TIMER), COMPATIBLE_TYPE(h.type),
           COMPATIBLE_TYPE(uv_handle_get_type(&h)));
    printf("greater than -1 for UV_TIMER, getter, cast = %d, %d, %d\n",
           UV_TIMER > -1, direct, cast);
    if (UV_TIMER != 13 || uv_handle_get_type(&h) != UV_TIMER || !cast) return 1;
    if (!_Generic(UV_TIMER, int: 1, default: 0)) return 2;
    return direct == _Generic(uv_handle_get_type(&h), int: 1, unsigned int: 0,
                              default: -1) ? 0 : 2;
}
