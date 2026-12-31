"""Check the complement of every named case, including holes in both tables."""


def misses(links):
    parts = ["import self::entry;\nimport examples::c::errname::miss;"]
    seen = set()
    for item in links:
        i = item["caller"]
        if item["version"] == "forward" and i not in seen:
            seen.add(i)
            sparse = "⟨Refl(), Refl(), Refl(), Refl()⟩" if item["platform"] == "linux" else "()"
            parts.append(f"""namespace C::Object::ErrName::Caller{i} {{
    theorem missing: Miss(build, tables, Source::ErrName::Build{i}::program) {{
        Miss::mk(Refl(), Refl(), {sparse})
    }}
}}""")
    return "\n\n".join(parts) + "\n"
