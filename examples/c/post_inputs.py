"""Recover all of post and the queue helpers from both threadpool.c compilations."""

import re

from flags import unique
from k1 import require
import notify_inputs
import queue_evidence
import submit_inputs

EXTRA = "node_bytes node_align next prev idle_bytes idle_align".split()
KEYS = submit_inputs.KEYS + EXTRA
INPUT = "globals heads node empty insert_tail post".split()


def probe(platform):
    checks = b"""
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_mutex_lock), void (*)(uv_mutex_t*)), "lock");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_mutex_unlock), void (*)(uv_mutex_t*)), "unlock");
_Static_assert(__builtin_types_compatible_p(__typeof__(&uv_cond_signal), void (*)(uv_cond_t*)), "signal");
_Static_assert(__builtin_types_compatible_p(__typeof__(&post), void (*)(struct uv__queue*, enum uv__work_kind)), "post");
_Static_assert(__builtin_types_compatible_p(__typeof__(wq), struct uv__queue), "ready list");
_Static_assert(__builtin_types_compatible_p(__typeof__(idle_threads), unsigned int), "idle count");
"""
    prefix, tail = submit_inputs.probe(platform).rsplit(b"\n};", 1)
    return checks + prefix + b""",
    sizeof(wq), _Alignof(struct uv__queue), __builtin_offsetof(struct uv__queue, next),
    __builtin_offsetof(struct uv__queue, prev), sizeof(idle_threads), _Alignof(unsigned int)
};""" + tail


def select(data):
    def only(rx):
        return unique(re.finditer(rx, data, re.M), str(rx)).span()

    def group(start, end):
        i = only(start)[0]
        j = only(end)[1]
        require(i < j, "unexpected order of static declarations")
        return [i, j]

    out = submit_inputs.select(data)
    header = queue_evidence.spans(data, pool=True)
    for k in ("node", "empty", "insert_tail"):
        out[k] = header[k]
    out["globals"] = group(rb"^static uv_cond_t cond;", rb"^static unsigned int idle_threads;")
    out["heads"] = group(rb"^static struct uv__queue wq;", rb"^static struct uv__queue slow_io_pending_wq;")
    start, body = only(rb"^static void post\([^;{}]*\{")
    stop = re.search(rb"^}$", data[body:], re.M)
    require(stop, "missing end of post")
    out["post"] = [start, body + stop.end()]
    return out


def collect(clients, out):
    return notify_inputs.collect(clients, out, select_spans=select, keys=KEYS, probe_for=probe)
