#include <stdint.h>

typedef int32_t Index;
typedef uint32_t Count;

int in_range(Index index, Count length) {
    return index >= 0 && index < length;
}
