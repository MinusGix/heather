#include <uv.h>

int above(const uv_handle_t* handle, int limit) {
  return uv_handle_get_type(handle) > limit;
}

int above_as_int(const uv_handle_t* handle, int limit) {
  return (int)uv_handle_get_type(handle) > limit;
}
