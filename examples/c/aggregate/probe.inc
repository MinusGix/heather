
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_buf_t *)0)->base), char **), "plain char pointer");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_buf_t *)0)->len), unsigned long *), "unsigned long");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_buf_init), uv_buf_t (*)(char *, unsigned int)), "signature");
_Static_assert((unsigned char)-1 == 255, "8-bit bytes");

__attribute__((used, section(".hprobe")))
const unsigned long long heather_buffer_probe[] = {
    sizeof(uv_buf_t), _Alignof(uv_buf_t), __builtin_offsetof(uv_buf_t, base),
    __builtin_offsetof(uv_buf_t, len), sizeof(((uv_buf_t *)0)->base),
    sizeof(((uv_buf_t *)0)->len), sizeof(unsigned int)
};
