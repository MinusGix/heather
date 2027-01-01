"""Measure the worker and its queue routines in both versions of threadpool.c."""

import json
import re

from flags import unique
from k1 import require
import notify_inputs
import post_inputs
import queue_evidence

EXTRA = "loop_lock ready async_field lock_bytes async_bytes".split()
KEYS = [*post_inputs.KEYS, *EXTRA]
INPUT = "counters sentinel threshold thread".split()


def probe(platform):
    checks = b"""
_Static_assert(__builtin_types_compatible_p(__typeof__(&worker), void (*)(void*)), "worker entry");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_thread_setname), int (*)(const char*)), "name");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_sem_post), void (*)(uv_sem_t*)), "semaphore");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_cond_wait), void (*)(uv_cond_t*, uv_mutex_t*)), "wait");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_async_send), int (*)(uv_async_t*)), "async");
_Static_assert(__builtin_types_compatible_p(__typeof__(&slow_work_thread_threshold), unsigned int (*)(void)), "limit");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_loop_t*)0)->wq_mutex), uv_mutex_t*), "loop lock");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_loop_t*)0)->wq_async), uv_async_t*), "loop signal");
_Static_assert(__builtin_types_compatible_p(__typeof__(&((uv_loop_t*)0)->wq), struct uv__queue*), "loop queue");
"""
    prefix, tail = post_inputs.probe(platform).rsplit(b"\n};", 1)
    return checks + prefix + b""",
    __builtin_offsetof(uv_loop_t, wq_mutex), __builtin_offsetof(uv_loop_t, wq),
    __builtin_offsetof(uv_loop_t, wq_async), sizeof(uv_mutex_t), sizeof(uv_async_t)
};""" + tail


def select(data):
    def only(rx):
        return list(unique(re.finditer(rx, data, re.M), str(rx)).span())

    spans = post_inputs.select(data)
    header = queue_evidence.spans(data, pool=True)
    for method in queue_evidence.METHODS:
        spans[method] = header[method]
    spans["counters"] = only(rb"^static unsigned int slow_io_work_running;\s*static unsigned int nthreads;")
    spans["sentinel"] = only(rb"^static struct uv__queue exit_message;")
    spans["threshold"] = only(rb"^static unsigned int slow_work_thread_threshold\([^;{}]*\)\s*\{[^{}]*\}")
    begin, body = only(rb"^static void worker\([^;{}]*\)\s*\{")
    end = re.search(rb"^}$", data[body:], re.M)
    require(end, "missing end of worker")
    spans["thread"] = [begin, body + end.end()]
    return spans


def collect(clients, out):
    items = notify_inputs.collect(clients, out, select_spans=select, keys=KEYS, probe_for=probe)
    for build in json.loads((clients / "receipt.json").read_bytes())["builds"]:
        key = build["platform"] + "_" + build["compiler"]
        items[key]["compile"] = build["platform"], build["units"]["pool"]["compile"]
    return items
