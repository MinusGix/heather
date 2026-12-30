"""Emit the allocator registration and successful callback proofs for a linked client."""

from check import literal
from k1 import require
from read import sha256, source_text


def client_source(folder, row):
    z = row["zeroed"]
    expanded = (folder / "client.i").read_bytes()
    require(z["expansion_sha256"] == sha256(expanded), "changed client expansion")
    part = expanded[slice(*z["range"])]
    require(sha256(part) == z["sha256"] and part == (folder / "zeroed.i").read_bytes(), "changed callback")
    return part


def site(entry, dest, code):
    return f"Resize::Machine::Site::mk({entry:#x}, {dest:#x}, {literal(bytes.fromhex(code))})"


def placement():
    return "⟨Refl(), Refl(), " + ", ".join(["le_of_leb(Refl())"] * 7) + "⟩"


def certificate(key, row, setter, client):
    win = str(row["profile"] == "mingw").lower()
    clang = str(row["driver"] == "clang").lower()
    s = row["setter"]
    delta = row["address"] - s["entry"]
    require(delta > 0, "unexpected layout")
    measured = site(s["entry"], row["address"], s["bytes"])
    invalid = row["probe"]["values"][-1]
    z = row["zeroed"]
    link = site(row["replacement"], z["landing"], z["bytes"])
    thunk = site(z["landing"], z["slot"], z["stub"])
    jump = z["delta"] % 2**64
    indirect = z["cell"] % 2**64
    t = f"{key}_pair.wrapper.target()"
    moves = f"[Zeroed::move({t}), Zeroed::one({t}), Zeroed::direct({key}_link.direct)]"
    stub = f"[Zeroed::indirect({key}_link.indirect)]"
    decide = "Refl(), λ _ _ => Refl(), λ _ _ => Refl()"
    fields = f"Expanded::{key}, Expanded::{key}_client, Resize::Library::{key}"
    return [
        source_text(key, setter),
        source_text(key + "_client", client),
        f"    fn {key} → Form {{ Form::mk({win}, {clang}, {delta:#x}) }}",
        f"    fn {key}_site → Site {{ Site::mk({measured}, {invalid:#x}) }}",
        f"    theorem {key}_proof: Checked(Expanded::{key}, {key}, {key}_site) {{\n"
        f"        ⟨Refl(), Refl(), Refl(), Code::encoded({key}.needs(), {key}.code(), Refl()), Refl()⟩\n    }}",
        f"    fn {key}_pair → Pair {{\n"
        f"        Pair::mk({key}, {key}_site, Resize::Machine::{key}_form, Resize::Machine::{key}_site)\n    }}",
        f"    theorem {key}_both: Both(Expanded::{key}, Resize::Library::{key}, {key}_pair) {{\n"
        f"        ⟨{key}_proof, Resize::Machine::{key}_wrapper, Refl(), Refl()⟩\n    }}",
        f"    fn {key}_link → Zeroed::Link {{\n"
        f"        Zeroed::Link::mk({link},\n            {thunk}, {jump:#x}, {indirect:#x})\n    }}",
        f"    theorem {key}_client: Zeroed::Verified(Expanded::{key}_client, {t}, {key}_link) {{\n"
        f"        ⟨Refl(), ⟨Refl(), Code::decoded({moves}, {decide}),\n"
        f"            Refl(), Code::decoded({stub}, {decide}).fst, Refl(), Refl(), Refl()⟩⟩\n    }}",
        f"    fn {key}_load(address: Linear) → Example::Load {{\n"
        f"        Example::Load::mk({key}_pair, {key}_link, address)\n    }}",
        f"    theorem {key}_switch(address: Linear, low: address.to_nat() < 2 ^ 47):\n"
        f"        Example::Checked({fields}, {key}_load(address), bv({row['handler']:#x}, 64)) {{\n"
        f"        Example::run({key}_both, {key}_client,\n            {placement()},\n"
        f"            low, ⟨Refl(), Refl(), Refl(), le_of_leb(Refl()), le_of_leb(Refl())⟩)\n    }}",
    ]
