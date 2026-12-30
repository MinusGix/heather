/* Compare the result with a real object and check the bytes on both
   sides of the field. Never inspect the pointer before the first set. */
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <uv.h>

#define CHECK(T, stem) do {                                                   \
    struct image { unsigned char l[16]; T obj; unsigned char r[16]; } box;    \
    unsigned char saved[sizeof box];                                         \
    unsigned char array[4096];                                               \
    const size_t start = offsetof(struct image, obj) + offsetof(T, data);    \
    const size_t end = start + sizeof box.obj.data;                           \
    memset(&box, 0x5a, sizeof box);                                          \
    for (size_t i = 0; i <= sizeof array + 3; ++i) {                         \
        void *p = i <= sizeof array ? (void *)(array + i) :                   \
                  i == sizeof array + 1 ? NULL :                             \
                  i == sizeof array + 2 ? (void *)&box.obj :                  \
                                           (void *)&box.obj.data;             \
        memcpy(saved, &box, sizeof saved);                                   \
        stem##_set_data(&box.obj, p);                                        \
        if (box.obj.data != p || memcmp(saved, &box, start) != 0 ||          \
            memcmp(saved + end, (unsigned char *)&box + end,                 \
                   sizeof box - end) != 0) return 1;                         \
        memcpy(saved, &box, sizeof saved);                                   \
        if (stem##_get_data(&box.obj) != p ||                                \
            memcmp(saved, &box, sizeof saved) != 0) return 2;                \
        ++count;                                                             \
    }                                                                         \
} while (0)

int main(void) {
    unsigned count = 0;
    CHECK(uv_handle_t, uv_handle);
    CHECK(uv_req_t, uv_req);
    CHECK(uv_loop_t, uv_loop);
    printf("%u set/get pairs passed\n", count);
    return 0;
}
