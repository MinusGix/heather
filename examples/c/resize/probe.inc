
/* Append to the build's preprocessed unit. Ask the same implementation
   about its declarations, record layout and target choices. */
_Static_assert(sizeof(int) == 4 && sizeof(size_t) == 8 && sizeof(void *) == 8, "LP64 or LLP64");
_Static_assert((size_t)-1 > 0 && (size_t)-1 == 0xffffffffffffffffULL &&
               (unsigned char)-1 == 255, "unsigned 64-bit size and octets");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_replace_allocator),
                int (*)(uv_malloc_func, uv_realloc_func, uv_calloc_func, uv_free_func)), "registration");
_Static_assert(sizeof(uv_malloc_func) == 8 && sizeof(uv_realloc_func) == 8 &&
               sizeof(uv_calloc_func) == 8 && sizeof(uv_free_func) == 8, "function pointer widths");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__malloc), void *(*)(size_t)), "malloc");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__realloc), void *(*)(void *, size_t)), "realloc");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__reallocf), void *(*)(void *, size_t)), "reallocf");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__free), void (*)(void *)), "free");
_Static_assert(__builtin_types_compatible_p(__typeof__(HEATHER_ERRNO()), int *), "errno location");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__allocator), uv__allocator_t *), "allocator");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__allocator.local_malloc),
                                            void *(**)(size_t)), "malloc slot");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__allocator.local_realloc),
                                            void *(**)(void *, size_t)), "realloc slot");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__allocator.local_calloc),
                                            void *(**)(size_t, size_t)), "calloc slot");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__allocator.local_free),
                                            void (**)(void *)), "free slot");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_hooks[] = {
    sizeof(uv__allocator_t), _Alignof(uv__allocator_t),
    __builtin_offsetof(uv__allocator_t, local_malloc), __builtin_offsetof(uv__allocator_t, local_realloc),
    __builtin_offsetof(uv__allocator_t, local_calloc), __builtin_offsetof(uv__allocator_t, local_free),
    (unsigned int)UV_EINVAL,
};
__attribute__((used, aligned(8), section(".hnull")))
const uv__allocator_t heather_null_callbacks = { 0, 0, 0, 0 };
