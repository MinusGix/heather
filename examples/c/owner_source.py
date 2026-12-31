"""Generate source obligations for all host and thread-pool compiler pairings."""

from copy import deepcopy

from field_checks import refuses
from k1 import check, require
from owner_inputs import KEYS
from read import source_text


IMPORTS = """import examples::c::owner::entry;
import std::core::option;
import std::data::list::list;

namespace C::Source::Owner::Measured {
    fn labels → Names {
        Names::mk(b"uv_loop_t", b"uv_async_t", b"uv_handle_t", b"uv_async_cb", b"uv_mutex_t",
            b"wq_async", b"wq_mutex", b"loop", b"async_cb")
    }

    fn site → Site {
        Site::mk(labels, Registration::mk(b"uv_async_init", b"uv__work_done"), b"uv_mutex_lock")
    }
"""


def fragment(pair):
    data = pair["data"]
    sources = "\n\n".join(source_text(k, raw) for k, raw in data.items() if k != "assignment")
    v = pair["layout"]
    path = ", ".join(str(v[k]) for k in ("loopSize", "member", "asyncSize", "back", "mutex", "mutexSize"))
    table = [v[k] for k in KEYS]
    order = "Inl" if v["alias"] < v["callback"] else "Inr"
    return f"""
    namespace {pair["name"]} {{
{sources}
        fn header → Header {{
            Header::mk(Expanded::uv_loop_t, Expanded::uv_async_t, Expanded::uv_handle_t, Expanded::uv_async_cb,
                Expanded::member, Expanded::mutex, Expanded::back, Expanded::alias, Expanded::callback)
        }}

        fn setup → Setup {{
            Setup::mk(Expanded::register, Expanded::signature, Expanded::store, Expanded::save)
        }}

        fn source → Slices {{
            Slices::mk(header, setup, Expanded::prefix, Expanded::replacement)
        }}

        fn layout → Layout {{
            Layout::mk(Store::Subobject::Path::mk({path}), {v["handleSize"]}, {v["alias"]}, {v["callback"]})
        }}

        fn measured → List<ℕ> {{ {table} }}

        theorem original: source.input(source.original).read() =
            Some(site.program(Store::Subobject::Method::subtract)) {{ Refl() }}

        theorem changed: source.input(source.replacement).read() =
            Some(site.program(Store::Subobject::Method::stored)) {{ Refl() }}

        theorem observations: measured = layout.table() {{ Refl() }}

        theorem checked: Checked(layout) {{
            Checked::mk(Store::Subobject::Fits::mk(by omega, by omega, by omega, by omega),
                by omega, Refl(), by omega, by omega, {order}(by omega), Refl())
        }}

        theorem edit: Edit(source, site, measured, layout) {{
            Edit::mk(original, changed, observations, checked)
        }}

        theorem entry(
            {{ t: Store::Subobject::Runtime }}, {{ a, h: Store::Address }}, {{ mem: Store::Pointers::Heap }},
            registration: Store::Subobject::Registration(t, site, layout, a, h, mem),
        ): Store::Subobject::Entry(source, site, layout, t, a, h, mem) {{
            Store::Subobject::enter(edit, registration)
        }}

        theorem limited(w: Store::Subobject::Objects, h: Store::Address, mem: Store::Pointers::Heap, arg: Store::Address):
            ¬ Calls(source.input(source.original), site, layout, w, Store::Subobject::Range::mk(h, layout.path.width),
                h, mem, arg)
        {{
            Store::Subobject::member_only(edit, by omega, w, h, mem, arg)
        }}
    }}
"""


def proposal(pairs):
    return IMPORTS + "\n".join(fragment(p) for p in pairs) + "}\n"


def controls(folder, sample):
    folder.mkdir()
    good = proposal([sample])
    path = folder / "unchanged.hthr"
    path.write_text(good)
    check(path, seconds=600)
    failures = []

    def reject(tag, text, goal="original"):
        stop = {"original": "changed", "changed": "observations", "observations": "checked", "checked": "edit"}[goal]
        end = "        theorem " + stop
        before = text.split(end)[0]
        require(end in text and before != good.split(end)[0], "unchanged control " + tag)
        marker = "omega: unproved" if tag in ("past", "overlap") else "Refl()"
        refuses(folder / (tag + ".hthr"), before + "    }\n}\n", goal, marker=marker)
        failures.append(tag)

    for tag, source, old, new in [
        ("register", "register", b"&loop->wq_async", b"&loop->other"),
        ("callback", "register", b"uv__work_done", b"another"),
        ("cast", "store", b"uv_handle_t", b"uv_async_t"),
        ("write", "store", b"(loop)", b"(other)"),
        ("save", "save", b"= async_cb", b"= another"),
        ("type", "uv_async_cb", b"uv_async_t", b"uv_loop_t"),
        ("alias", "alias", b"loop;", b"other;"),
        ("distance", "prefix", b"wq_async", b"other"),
        ("add", "prefix", b"(handle) -", b"(handle) +"),
        ("lock", "prefix", b"wq_mutex", b"other"),
        ("callee", "prefix", b"uv_mutex_lock", b"uv_mutex_unlock"),
        ("read", "replacement", b"handle->loop", b"handle->other"),
        ("suffix", "replacement", b"wq_mutex);", b"wq_mutex); return;"),
    ]:
        wrong = deepcopy(sample)
        wrong["data"][source] = sample["data"][source].replace(old, new, 1)
        reject(tag, proposal([wrong]), "changed" if source == "replacement" else "original")

    readings = [sample["layout"][k] for k in KEYS]
    bad = list(readings)
    bad[-1] += 8
    reject("measurement", good.replace(str(readings), str(bad), 1), "observations")
    for tag, key, value in [
        ("offset", "alias", 16),
        ("overlap", "callback", sample["layout"]["back"]),
        ("past", "member", sample["layout"]["loopSize"]),
        ("unaligned", "mutex", sample["layout"]["mutex"] - 1),
    ]:
        wrong = deepcopy(sample)
        wrong["layout"][key] = value
        reject(tag, proposal([wrong]), "checked")
    print("Rejected", len(failures), "changes to the callback, stores and layouts", flush=True)
    return failures
