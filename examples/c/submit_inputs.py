"""Read the submit, worker and completion definitions from one thread pool translation unit."""

import re

from flags import unique
from k1 import require
import notify_inputs

EXTRA = ("tag_size tag_value invalid kind_bytes cpu slow work job_owner work_bytes done_bytes "
         "job_owner_bytes queue_bytes work_cb_bytes internal internal_size").split()
KEYS = [*notify_inputs.KEYS, *EXTRA]
HEADER = (*notify_inputs.HEADER, "tags", "kinds", "invalid")


def probe(platform):
    checks = b"""
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_work_t*)0)->type), uv_req_type), "tag");
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_work_t*)0)->work_cb), uv_work_cb), "worker");
_Static_assert(__builtin_types_compatible_p(__typeof__(((struct uv__work*)0)->loop), uv_loop_t*), "job owner");
_Static_assert(__builtin_types_compatible_p(__typeof__(((struct uv__work*)0)->work), void (*)(struct uv__work*)), "job work");
_Static_assert(__builtin_types_compatible_p(__typeof__(((struct uv__work*)0)->wq), struct uv__queue), "node");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__queue_work), void (*)(struct uv__work*)), "work site");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv__queue_done), void (*)(struct uv__work*, int)), "done site");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_once), void (*)(uv_once_t*, void (*)(void))), "once");
_Static_assert(__builtin_types_compatible_p(__typeof__(&init_once), void (*)(void)), "initialize");
_Static_assert(__builtin_types_compatible_p(__typeof__(&once), uv_once_t*), "guard");
_Static_assert(UV_EINVAL < 0 && UV_WORK >= 0, "constant signs");
"""
    values = b""",
    sizeof(uv_req_type), UV_WORK, (unsigned int)UV_EINVAL, sizeof(enum uv__work_kind),
    UV__WORK_CPU, UV__WORK_SLOW_IO,
    __builtin_offsetof(struct uv__work, work), __builtin_offsetof(struct uv__work, loop),
    sizeof(((struct uv__work*)0)->work), sizeof(((struct uv__work*)0)->done),
    sizeof(((struct uv__work*)0)->loop), sizeof(struct uv__queue), sizeof(uv_work_cb),
"""
    if platform == "windows":
        checks += b"""
_Static_assert(__builtin_types_compatible_p(__typeof__(((uv_work_t*)0)->u.io.overlapped.Internal), ULONG_PTR), "io");
_Static_assert((ULONG_PTR)-1 > 0, "unsigned Internal");
"""
        values += b"    __builtin_offsetof(uv_work_t, u.io.overlapped.Internal), sizeof(((uv_work_t*)0)->u.io.overlapped.Internal)"
    else:
        require(platform == "linux", "unsupported request ABI")
        values += b"    0, 0"
    prefix, tail = notify_inputs.PROBE.rsplit(b"\n};", 1)
    return checks + prefix + values + b"\n};" + tail


def select(data):
    def only(rx):
        return list(unique(re.finditer(rx, data, re.M), str(rx)).span())

    result = notify_inputs.select(data)
    result.update(
        tags=only(rb"^typedef enum \{\s*UV_UNKNOWN_REQ\s*=[^{}]+\} uv_req_type;"),
        kinds=only(rb"^enum uv__work_kind \{[^{}]+\};"),
        invalid=only(rb"\bUV_EINVAL\s*=(?:\n# [^\n]*|[^,\n]|\n(?!# ))*,"),
        enqueue=only(rb"^void uv__work_submit\([^;{}]*\{[^{}]*\}"),
        work=only(rb"^static void uv__queue_work\([^;{}]*\{[^{}]*\}"),
    )
    return result


def collect(clients, out):
    return notify_inputs.collect(clients, out, select_spans=select, keys=KEYS, probe_for=probe)
