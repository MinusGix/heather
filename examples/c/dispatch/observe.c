/* Exercise the Windows mapping and the write-specific caller on the
   same inputs. Keep calls in the linked program for the proofs. */
#include <limits.h>
#include <stdio.h>
#include <uv.h>

extern int uv_translate_write_sys_error(int);

int main(void) {
    const int extra[] = {INT_MIN, INT_MIN + 1, -4095, -1, INT_MAX};
    for (int i = -5; i <= 11005; i++) {
        int error = i < 0 ? extra[i + 5] : i;
        int mapped = uv_translate_sys_error(error);
        int write_error = uv_translate_write_sys_error(error);
        if (printf("%d %d %d\n", error, mapped, write_error) < 0)
            return 1;
    }
    return 0;
}
