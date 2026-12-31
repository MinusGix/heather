"""Check each near call from the real error-name routine in the eight original images."""

from check import literal
import errname_path
import lift_code
from k1 import require
from strings_links import member, name
from strings_proof import object_data


def group(item, provider):
    prefix = name(item["copy"], provider)
    return f"C::Object::Lift::{prefix}::Caller{item['caller']}"


def label(item, provider, index):
    return f"{group(item, provider)}::Site{index}"


def sites(item, caller, provider):
    i, j = item["caller"], item["copy"]
    image = item["image"]
    form = "Strings::Form::" + provider["driver"]
    body = literal(bytes.fromhex(image["body"]))
    parts = [f"""namespace C::Object::Lift::{name(j, provider)}::Caller{i} {{
    fn body → List<u8> {{ {body} }}

    theorem function: body = {form}.code(abi).bytes() {{ Refl() }}
{errname_path.setup(item, caller, form)}
"""]
    for index, call in enumerate(image["calls"]):
        raw = bytes.fromhex(call["instruction"])
        require(len(raw) == 5 and raw[0] == 0xe8, "not a direct call")
        delta = int.from_bytes(raw[1:], "little", signed=True) % 2**64
        parts.append(f"""    namespace Site{index} {{
        fn site → Strings::Site {{
            Strings::Site::mk({call["pc"]}, {image["copy"]}, {delta}, {literal(raw)}, body)
        }}

        theorem instruction: AsmLine::Right(Relay::call(site.rel)) {{
            (Code::decoded([Relay::call(site.rel)], Refl(), λ _ _ => Refl(), λ _ _ => Refl())).fst
        }}

        theorem branch: bv(site.pc + (5 + site.rel), 64) = bv(site.dest, 64) {{ Refl() }}

        theorem measured: site.instruction = Relay::call(site.rel).bytes {{ Refl() }}

        theorem route: ErrName::Route(abi, {form}, object, features, site,
            Source::ErrName::Build{i}::input, Source::ErrName::Build{i}::program,
            Source::Strings::Build{j}::input, Source::Strings::Build{j}::Edited::input)
        {{
            ErrName::Route::mk(Strings::Linked::mk(member, instruction, branch, measured, function),
                Source::ErrName::Caller{i}Copy{j}::change, Source::ErrName::Build{i}::valid)
        }}
{errname_path.invoke(call)}
    }}""")
    parts.append("}")
    return "\n\n".join(parts)


def proposal(links, providers):
    functions = [p["function"] for p in providers]
    parts = ["import self::names;\nimport examples::c::errname::invoke;\n" + lift_code.imports(functions)]
    for i, provider in enumerate(providers):
        parts.append(lift_code.unit(f"Strings{i}", object_data(provider), [provider["function"]]))
        parts.append(member(i, provider))
    for item in links:
        if item["version"] == "forward":
            parts.append(sites(item, providers[item["caller"]], providers[item["copy"]]))
    return "\n\n".join(parts)
