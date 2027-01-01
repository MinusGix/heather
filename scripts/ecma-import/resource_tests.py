"""Pinned Test262 modules for explicit resource management and namespaces.

The hash on a folder includes imported fixtures. Test scripts, module
entry points and the sources imported by those modules have different
execution requirements.
"""
from pathlib import Path
import re
import subprocess


RESOURCES = {
    "test/language/statements/using": (
        "7fa82a9218d775ed9349faea07fda1978541d9458dfb39a7a4aaed087d88eb59",
        ("asyncHelpers.js", "doneprintHandle.js", "propertyHelper.js"),
    ),
    "test/language/statements/using/syntax": (
        "88a76ca2a38baf5c13c7c85017dcfb257f26e6837d396ec5cab557a98c397371",
        (),
    ),
    "test/language/statements/await-using": (
        "3c42a3804856d829c171c83bb5f8e48e89bee1d74808eabdccb1f9f5b68c474c",
        ("asyncHelpers.js", "deepEqual.js", "doneprintHandle.js", "propertyHelper.js"),
    ),
    "test/language/statements/await-using/syntax": (
        "f69fc542423145492ea516dfcb9377b31f588d74c80ba52d7eaa3c176a9f9fa8",
        ("asyncHelpers.js", "doneprintHandle.js"),
    ),
    "test/built-ins/AsyncDisposableStack": (
        "72976880eb3f652d4756475c30b51d237583b8212330bf12ddaebc42274bd79d",
        ("isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/AsyncDisposableStack/prototype": (
        "5dc1b64b9dfab6645c00f38d2d6a18dcb32da5d086fbf010cbb5c181501a33ad",
        ("propertyHelper.js",),
    ),
    "test/built-ins/AsyncDisposableStack/prototype/adopt": (
        "5cec6040cc07c8fd9bac7d94c29445418471a3221f6b1d04fa0a5bbf3b3930c8",
        ("asyncHelpers.js", "doneprintHandle.js", "isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/AsyncDisposableStack/prototype/defer": (
        "a4823c4f4cbcc93464a411667076a598e13817faf39aa2d70d67ad93b730a523",
        ("asyncHelpers.js", "doneprintHandle.js", "isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/AsyncDisposableStack/prototype/disposeAsync": (
        "2b440c9ede0e2fe42a75f4296a76c69a86aed6c18a8bebf5c22a674df33f075f",
        ("asyncHelpers.js", "doneprintHandle.js", "isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/AsyncDisposableStack/prototype/disposed": (
        "8477cfda69468e840067b86d0f03f27f072aebfcdbc90f45bbf98adbda2fa1c3",
        ("propertyHelper.js",),
    ),
    "test/built-ins/AsyncDisposableStack/prototype/move": (
        "abc79926fad11f720f35de0dc3b495a30ee901c7b7143660794038c8fcbd73c9",
        ("asyncHelpers.js", "deepEqual.js", "doneprintHandle.js", "isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/AsyncDisposableStack/prototype/use": (
        "2c6694c4214bc767f33b21af806c000887ab67a40c77acc626195c6794362af6",
        ("asyncHelpers.js", "deepEqual.js", "doneprintHandle.js", "isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/DisposableStack": (
        "0cc083ab7715c91bf2f480a7d2f475fa1e2f53832a5c8baccae4a71c55f4cd24",
        ("isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/DisposableStack/prototype": (
        "83a6e4a0938fd2ba245349bfd4e7b4196123d797c20f699e4f21b4573a44b81a",
        ("propertyHelper.js",),
    ),
    "test/built-ins/DisposableStack/prototype/adopt": (
        "6ada2bdea20e555366bba2a97c238a0f2506b062dcf11a5e0ff868cde3377ea2",
        ("isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/DisposableStack/prototype/defer": (
        "8ee4f01e32c933e181e8e6df986bc55ed1e39eeff0704bc43899e413b9ffe5c6",
        ("isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/DisposableStack/prototype/dispose": (
        "f517796f7b0419edbc124e03e69bee0b68f4a7f23d4ffa7403712aa19c51ca6a",
        ("isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/DisposableStack/prototype/disposed": (
        "bf70fa3e1e14e7731f2ba63d9a36fab77f86ab9194b05c366ee156b22252b211",
        ("propertyHelper.js",),
    ),
    "test/built-ins/DisposableStack/prototype/move": (
        "1bf3fec2bbedd66386e3d30f45d3675eec105bd520708e2a22216b9bcd6552ea",
        ("deepEqual.js", "isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/DisposableStack/prototype/use": (
        "ec5dcdad76089fb81eff62b42136142141958926ca2b1dea84c0cadf6cd77a87",
        ("isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/SuppressedError": (
        "64db0bed5e150416945aa0615b74d6f1442c1793dad27e4dee462234862ec474",
        ("isConstructor.js", "propertyHelper.js"),
    ),
    "test/built-ins/SuppressedError/prototype": (
        "1c588768c3662ae495af19a22250cabdf3ce1df3791c6084fbe408bae5f92992",
        ("propertyHelper.js",),
    ),
}


def fixtures(tests):
    files = {name for name in tests if name.endswith("_FIXTURE.js")}
    imports = {name for source in tests.values() for name in
               re.findall(r"^(?:import|export) .+ from '\./([\w.-]+_FIXTURE\.js)';+$", source, re.M)}
    if files != imports:
        raise ValueError("missing or unreferenced module fixture")
    return files


def module(source):
    flags = re.findall(r"^flags: (.+)$", source, re.M)
    if flags not in (["[module]"], ["[module, async]"]):
        return False
    if "negative:" in source or ("$DONE(" in source) != (flags == ["[module, async]"]):
        raise ValueError("expected a positive module and matching completion flag")
    return True


def run_module(engine, directory, node, source, harness, done, imports, *, entry="case.mjs"):
    # Load the original text as an actual module. Static imports have
    # to see the complete evaluation, including the fixture's disposal.
    # A namespace test can import itself or receive a re-export from
    # a cyclic fixture. Its entry point must keep the original basename.
    if not re.fullmatch(r"[\w.-]+\.m?js", entry) or entry in imports:
        raise ValueError("unexpected module entry name")
    modules = Path(directory) / "modules"
    modules.mkdir(exist_ok=True)
    (modules / "package.json").write_text('{"type":"module"}\n', encoding="utf-8")
    for name, code in imports.items():
        if not re.fullmatch(r"[\w.-]+_FIXTURE\.js", name):
            raise ValueError("unexpected module fixture name")
        (modules / name).write_text(code, encoding="utf-8")
    (modules / entry).write_text(source, encoding="utf-8")
    signals = ["import complete"]
    if "$DONE(" in source:
        if not done:
            raise ValueError("missing pinned async completion handler")
        harness += done
        signals.insert(0, "Test262:AsyncTestComplete")
    driver = Path(directory) / "module-driver.js"
    prelude = "globalThis.print = text => console.log(text);\n" if node else ""
    driver.write_text(prelude + harness + f"""
import("./modules/{entry}").then(
  () => print("import complete"),
  e => print("import failed: " + String(e))
);
""", encoding="utf-8")
    run = subprocess.run([engine, str(driver)], capture_output=True, text=True, timeout=20)
    if run.returncode < 0:
        raise ValueError(f"{engine} received signal {-run.returncode} running a test module")
    if run.returncode:
        return f"exit {run.returncode}: {(run.stderr or run.stdout)[-600:].strip()}"
    if run.stdout.strip().splitlines() != signals:
        return f"expected {signals}, received {run.stdout.strip()!r}"
    return None
