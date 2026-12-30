#!/usr/bin/env python3
"""Deterministic generator for synthetic valid edge-case and malformed ELF64 test fixtures.

License: MIT OR Apache-2.0 (same as Heather).
Re-run from repo root: `python3 vendor/elf-tests/generate_edge_cases.py`.
"""
import json
import os
import struct

ROOT = os.path.dirname(os.path.abspath(__file__))
VALID_DIR = os.path.join(ROOT, "synthetic", "valid")
MALFORMED_DIR = os.path.join(ROOT, "synthetic", "malformed")

os.makedirs(VALID_DIR, exist_ok=True)
os.makedirs(MALFORMED_DIR, exist_ok=True)

# Minimal x86-64 exit(0): mov eax, 60; xor edi, edi; syscall
TINY_CODE = b"\xb8\x3c\x00\x00\x00\x31\xff\x0f\x05"


def pack_ehdr(
    *,
    magic=b"\x7fELF",
    ei_class=2,
    ei_data=1,
    ei_version=1,
    ei_osabi=0,
    ei_abiversion=0,
    e_type=2,
    e_machine=62,
    e_version=1,
    e_entry=0,
    e_phoff=0,
    e_shoff=0,
    e_flags=0,
    e_ehsize=64,
    e_phentsize=0,
    e_phnum=0,
    e_shentsize=0,
    e_shnum=0,
    e_shstrndx=0,
):
    ident = magic + bytes([ei_class, ei_data, ei_version, ei_osabi, ei_abiversion]) + b"\x00" * 7
    assert len(ident) == 16
    return ident + struct.pack(
        "<HHIQQQIHHHHHH",
        e_type,
        e_machine,
        e_version,
        e_entry,
        e_phoff,
        e_shoff,
        e_flags,
        e_ehsize,
        e_phentsize,
        e_phnum,
        e_shentsize,
        e_shnum,
        e_shstrndx,
    )


def pack_phdr(
    *,
    p_type=1,
    p_flags=5,
    p_offset=0,
    p_vaddr=0,
    p_paddr=0,
    p_filesz=0,
    p_memsz=0,
    p_align=4096,
):
    return struct.pack(
        "<IIQQQQQQ",
        p_type,
        p_flags,
        p_offset,
        p_vaddr,
        p_paddr,
        p_filesz,
        p_memsz,
        p_align,
    )


def pack_shdr(
    *,
    sh_name=0,
    sh_type=0,
    sh_flags=0,
    sh_addr=0,
    sh_offset=0,
    sh_size=0,
    sh_link=0,
    sh_info=0,
    sh_addralign=0,
    sh_entsize=0,
):
    return struct.pack(
        "<IIQQQQIIQQ",
        sh_name,
        sh_type,
        sh_flags,
        sh_addr,
        sh_offset,
        sh_size,
        sh_link,
        sh_info,
        sh_addralign,
        sh_entsize,
    )


def pack_sym(
    *,
    st_name=0,
    st_info=0,
    st_other=0,
    st_shndx=0,
    st_value=0,
    st_size=0,
):
    return struct.pack(
        "<IBBHQQ",
        st_name,
        st_info,
        st_other,
        st_shndx,
        st_value,
        st_size,
    )


def pack_rela(*, r_offset=0, r_sym=0, r_type=0, r_addend=0):
    return struct.pack("<QIIq", r_offset, r_type, r_sym, r_addend)


def pack_dyn(*, d_tag=0, d_val=0):
    return struct.pack("<QQ", d_tag, d_val)


def align_up(n, a):
    r = n % a
    return n if r == 0 else n + (a - r)


def pack_note(name, desc, n_type, align=4):
    a = 8 if align == 8 else 4
    hdr = struct.pack("<III", len(name), len(desc), n_type)
    name_pad = align_up(12 + len(name), a) - (12 + len(name))
    desc_off = 12 + len(name) + name_pad
    desc_pad = align_up(desc_off + len(desc), a) - (desc_off + len(desc))
    return hdr + name + b"\x00" * name_pad + desc + b"\x00" * desc_pad


def write_fixture(subdir, name, data):
    path = os.path.join(ROOT, "synthetic", subdir, name)
    with open(path, "wb") as f:
        f.write(data)
    return f"synthetic/{subdir}/{name}"


def build_valid_fixtures():
    records = []

    # 1. Header-only empty ELF64 (ET_NONE, no phdrs, no shdrs)
    data = pack_ehdr(e_type=0, e_machine=62)
    records.append({
        "path": write_fixture("valid", "empty_no_tables.elf", data),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 0,
        "expected_e_machine": 62,
        "expected_phnum": 0,
        "expected_shnum": 0,
        "notes": "Minimal 64-byte header-only ELF64 (e_phnum=0, e_shnum=0, e_shstrndx=0)",
    })

    # 2. Corkami-style minimal ET_EXEC (1 PT_LOAD RX, e_shnum=0)
    code_off = 64 + 56
    entry = 0x400000 + code_off
    ehdr = pack_ehdr(
        e_type=2,
        e_machine=62,
        e_entry=entry,
        e_phoff=64,
        e_phentsize=56,
        e_phnum=1,
    )
    phdr = pack_phdr(
        p_type=1,
        p_flags=5,
        p_offset=code_off,
        p_vaddr=entry,
        p_paddr=entry,
        p_filesz=len(TINY_CODE),
        p_memsz=len(TINY_CODE),
        p_align=4096,
    )
    minimal_exec = ehdr + phdr + TINY_CODE
    records.append({
        "path": write_fixture("valid", "minimal_et_exec.elf", minimal_exec),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 2,
        "expected_e_machine": 62,
        "expected_phnum": 1,
        "expected_shnum": 0,
        "notes": "Minimal 129-byte ET_EXEC with 1 RX PT_LOAD and stripped section table",
    })

    # 3. Minimal static PIE ET_DYN with PT_GNU_STACK + PT_LOAD
    pie_off = 64 + 2 * 56
    pie_vaddr = 0x1000 + pie_off
    pie = (
        pack_ehdr(
            e_type=3,
            e_machine=62,
            e_entry=pie_vaddr,
            e_phoff=64,
            e_phentsize=56,
            e_phnum=2,
        )
        + pack_phdr(p_type=0x6474E551, p_flags=6, p_offset=0, p_vaddr=0, p_paddr=0, p_filesz=0, p_memsz=0, p_align=0)
        + pack_phdr(p_type=1, p_flags=5, p_offset=pie_off, p_vaddr=pie_vaddr, p_paddr=pie_vaddr, p_filesz=len(TINY_CODE), p_memsz=len(TINY_CODE), p_align=4096)
        + TINY_CODE
    )
    records.append({
        "path": write_fixture("valid", "minimal_et_dyn_pie.elf", pie),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 3,
        "expected_e_machine": 62,
        "expected_phnum": 2,
        "expected_shnum": 0,
        "notes": "Minimal static PIE ET_DYN with NX PT_GNU_STACK and RX PT_LOAD",
    })

    # 4. Minimal ET_REL with .text, .rodata, SHT_NOBITS .bss (65536 bytes > file size!), SHT_RELA, .shstrtab
    shstrtab = b"\x00.text\x00.rodata\x00.bss\x00.rela.text\x00.shstrtab\x00"
    rodata = b"heather\x00"
    rela_entry = struct.pack("<QQq", 0, (0 << 32) | 2, 0)  # 24-byte Elf64_Rela
    shoff = 64
    shnum = 6
    payload_start = shoff + shnum * 64
    text_off = payload_start
    ro_off = text_off + len(TINY_CODE)
    rela_off = ro_off + len(rodata)
    str_off = rela_off + len(rela_entry)
    rel = (
        pack_ehdr(
            e_type=1,
            e_machine=62,
            e_shoff=shoff,
            e_shentsize=64,
            e_shnum=shnum,
            e_shstrndx=5,
        )
        + pack_shdr()  # 0: SHT_NULL
        + pack_shdr(sh_name=1, sh_type=1, sh_flags=6, sh_offset=text_off, sh_size=len(TINY_CODE), sh_addralign=16)  # 1: .text
        + pack_shdr(sh_name=7, sh_type=1, sh_flags=2, sh_offset=ro_off, sh_size=len(rodata), sh_addralign=8)  # 2: .rodata
        + pack_shdr(sh_name=15, sh_type=8, sh_flags=3, sh_offset=rela_off, sh_size=65536, sh_addralign=16)  # 3: .bss (SHT_NOBITS!)
        + pack_shdr(sh_name=20, sh_type=4, sh_flags=0x40, sh_offset=rela_off, sh_size=len(rela_entry), sh_link=0, sh_info=1, sh_addralign=8, sh_entsize=24)  # 4: .rela.text
        + pack_shdr(sh_name=31, sh_type=3, sh_flags=0, sh_offset=str_off, sh_size=len(shstrtab), sh_addralign=1)  # 5: .shstrtab
        + TINY_CODE
        + rodata
        + rela_entry
        + shstrtab
    )
    records.append({
        "path": write_fixture("valid", "minimal_et_rel.o", rel),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 1,
        "expected_e_machine": 62,
        "expected_phnum": 0,
        "expected_shnum": 6,
        "notes": "ET_REL with .text, .rodata, 64 KiB SHT_NOBITS .bss (> file size), SHT_RELA, and .shstrtab",
    })

    # 5. Extended table strides (e_phentsize=64 > 56, e_shentsize=72 > 64)
    phoff = 64
    phentsize = 64
    shoff = phoff + phentsize
    shentsize = 72
    code_off = shoff + 2 * shentsize
    ext = (
        pack_ehdr(
            e_type=2,
            e_machine=62,
            e_entry=0x400000 + code_off,
            e_phoff=phoff,
            e_shoff=shoff,
            e_phentsize=phentsize,
            e_phnum=1,
            e_shentsize=shentsize,
            e_shnum=2,
            e_shstrndx=0,
        )
        + pack_phdr(p_type=1, p_flags=5, p_offset=code_off, p_vaddr=0x400000 + code_off, p_paddr=0x400000 + code_off, p_filesz=len(TINY_CODE), p_memsz=len(TINY_CODE), p_align=4096)
        + b"\x00" * (phentsize - 56)
        + pack_shdr() + b"\x00" * (shentsize - 64)
        + pack_shdr(sh_type=1, sh_flags=6, sh_offset=code_off, sh_size=len(TINY_CODE), sh_addralign=16) + b"\x00" * (shentsize - 64)
        + TINY_CODE
    )
    records.append({
        "path": write_fixture("valid", "extended_stride.elf", ext),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 2,
        "expected_e_machine": 62,
        "expected_phnum": 1,
        "expected_shnum": 2,
        "notes": "Valid ELF64 with extended strides e_phentsize=64 (>56) and e_shentsize=72 (>64)",
    })

    # 6. Non-zero OSABI (Linux=3), ABIVERSION=1, AArch64, PT_NULL + PT_NOTE + PT_GNU_STACK + PT_LOAD (p_align=0)
    note = b"\x04\x00\x00\x00\x04\x00\x00\x00\x01\x00\x00\x00GNU\x00\x01\x02\x03\x04"
    note_off = 64 + 4 * 56
    osabi_elf = (
        pack_ehdr(
            ei_osabi=3,
            ei_abiversion=1,
            e_type=2,
            e_machine=183,
            e_entry=0x400000 + note_off,
            e_phoff=64,
            e_phentsize=56,
            e_phnum=4,
        )
        + pack_phdr(p_type=0, p_flags=0, p_offset=999999, p_vaddr=123, p_paddr=0, p_filesz=999999, p_memsz=0, p_align=3)  # PT_NULL ignored
        + pack_phdr(p_type=4, p_flags=4, p_offset=note_off, p_vaddr=0, p_paddr=0, p_filesz=len(note), p_memsz=0, p_align=4)  # PT_NOTE
        + pack_phdr(p_type=0x6474E551, p_flags=6, p_offset=0, p_vaddr=0, p_paddr=0, p_filesz=0, p_memsz=0, p_align=16)  # PT_GNU_STACK
        + pack_phdr(p_type=1, p_flags=5, p_offset=note_off, p_vaddr=0x400000 + note_off, p_paddr=0, p_filesz=len(note), p_memsz=len(note), p_align=0)  # PT_LOAD align=0
        + note
    )
    records.append({
        "path": write_fixture("valid", "osabi_linux_notes.elf", osabi_elf),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 2,
        "expected_e_machine": 183,
        "expected_phnum": 4,
        "expected_shnum": 0,
        "notes": "EI_OSABI=3 (Linux), AArch64, PT_NULL (ignored fields), PT_NOTE, PT_GNU_STACK, PT_LOAD with p_align=0",
    })

    # 7. Structurally valid ELF64 with RWX PT_LOAD (PF_R|PF_W|PF_X=7) — accepted by Elf::Raw, flagged by wx_clean
    rwx = (
        pack_ehdr(
            e_type=2,
            e_machine=62,
            e_entry=0x400000 + 120,
            e_phoff=64,
            e_phentsize=56,
            e_phnum=1,
        )
        + pack_phdr(p_type=1, p_flags=7, p_offset=120, p_vaddr=0x400000 + 120, p_paddr=0x400000 + 120, p_filesz=len(TINY_CODE), p_memsz=len(TINY_CODE), p_align=4096)
        + TINY_CODE
    )
    records.append({
        "path": write_fixture("valid", "rwx_segment.elf", rwx),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 2,
        "expected_e_machine": 62,
        "expected_phnum": 1,
        "expected_shnum": 0,
        "notes": "Structurally valid ELF64 with RWX PT_LOAD (accepted by Elf::Raw, flagged wx_clean=false)",
    })

    # 8. Valid ET_REL using SHN_XINDEX (0xffff) for e_shstrndx (stored in shdr[0].sh_link) + SHT_SYMTAB_SHNDX
    shstr_xi = b"\x00.text\x00.symtab\x00.strtab\x00.symtab_shndx\x00.shstrtab\x00"
    strtab_xi = b"\x00_start\x00"
    symtab_xi = (
        pack_sym(st_name=0, st_info=0, st_shndx=0)
        + pack_sym(st_name=1, st_info=0x12, st_shndx=0xFFFF, st_value=0, st_size=len(TINY_CODE))
    )
    shndx_xi = struct.pack("<II", 0, 1)
    xi_shnum = 6
    xi_text_off = 64 + xi_shnum * 64
    xi_sym_off = xi_text_off + len(TINY_CODE)
    xi_str_off = xi_sym_off + len(symtab_xi)
    xi_shndx_off = xi_str_off + len(strtab_xi)
    xi_shstr_off = xi_shndx_off + len(shndx_xi)
    valid_shn_xindex = (
        pack_ehdr(
            e_type=1,
            e_machine=62,
            e_shoff=64,
            e_shentsize=64,
            e_shnum=xi_shnum,
            e_shstrndx=0xFFFF,
        )
        + pack_shdr(sh_link=5)  # 0: SHT_NULL with extended shstrndx in sh_link
        + pack_shdr(sh_name=1, sh_type=1, sh_flags=6, sh_offset=xi_text_off, sh_size=len(TINY_CODE), sh_addralign=16)  # 1: .text
        + pack_shdr(sh_name=7, sh_type=2, sh_offset=xi_sym_off, sh_size=len(symtab_xi), sh_link=3, sh_info=1, sh_addralign=8, sh_entsize=24)  # 2: .symtab
        + pack_shdr(sh_name=15, sh_type=3, sh_offset=xi_str_off, sh_size=len(strtab_xi), sh_addralign=1)  # 3: .strtab
        + pack_shdr(sh_name=23, sh_type=18, sh_offset=xi_shndx_off, sh_size=len(shndx_xi), sh_link=2, sh_addralign=4, sh_entsize=4)  # 4: .symtab_shndx
        + pack_shdr(sh_name=37, sh_type=3, sh_offset=xi_shstr_off, sh_size=len(shstr_xi), sh_addralign=1)  # 5: .shstrtab
        + TINY_CODE
        + symtab_xi
        + strtab_xi
        + shndx_xi
        + shstr_xi
    )
    records.append({
        "path": write_fixture("valid", "valid_shn_xindex.o", valid_shn_xindex),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 1,
        "expected_e_machine": 62,
        "expected_phnum": 0,
        "expected_shnum": xi_shnum,
        "notes": "ET_REL with SHN_XINDEX e_shstrndx (shdr[0].sh_link=5) and SHT_SYMTAB_SHNDX",
    })

    # 9. Valid ET_REL with SHT_GROUP (GRP_COMDAT) and valid member section index
    shstr_grp = b"\x00.group\x00.text._Z3foov\x00.symtab\x00.strtab\x00.shstrtab\x00"
    strtab_grp = b"\x00_Z3foov\x00"
    symtab_grp = (
        pack_sym(st_name=0, st_info=0, st_shndx=0)
        + pack_sym(st_name=1, st_info=0x12, st_shndx=2, st_value=0, st_size=len(TINY_CODE))
    )
    group_payload = struct.pack("<II", 1, 2)  # GRP_COMDAT=1, member section 2 (.text._Z3foov)
    grp_shnum = 6
    grp_off = 64 + grp_shnum * 64
    grp_text_off = grp_off + len(group_payload)
    grp_sym_off = grp_text_off + len(TINY_CODE)
    grp_str_off = grp_sym_off + len(symtab_grp)
    grp_shstr_off = grp_str_off + len(strtab_grp)
    valid_sht_group = (
        pack_ehdr(
            e_type=1,
            e_machine=62,
            e_shoff=64,
            e_shentsize=64,
            e_shnum=grp_shnum,
            e_shstrndx=5,
        )
        + pack_shdr()  # 0: SHT_NULL
        + pack_shdr(sh_name=1, sh_type=17, sh_offset=grp_off, sh_size=len(group_payload), sh_link=3, sh_info=1, sh_addralign=4, sh_entsize=4)  # 1: .group
        + pack_shdr(sh_name=8, sh_type=1, sh_flags=0x206, sh_offset=grp_text_off, sh_size=len(TINY_CODE), sh_addralign=16)  # 2: .text._Z3foov
        + pack_shdr(sh_name=22, sh_type=2, sh_offset=grp_sym_off, sh_size=len(symtab_grp), sh_link=4, sh_info=1, sh_addralign=8, sh_entsize=24)  # 3: .symtab
        + pack_shdr(sh_name=30, sh_type=3, sh_offset=grp_str_off, sh_size=len(strtab_grp), sh_addralign=1)  # 4: .strtab
        + pack_shdr(sh_name=38, sh_type=3, sh_offset=grp_shstr_off, sh_size=len(shstr_grp), sh_addralign=1)  # 5: .shstrtab
        + group_payload
        + TINY_CODE
        + symtab_grp
        + strtab_grp
        + shstr_grp
    )
    records.append({
        "path": write_fixture("valid", "valid_sht_group.o", valid_sht_group),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 1,
        "expected_e_machine": 62,
        "expected_phnum": 0,
        "expected_shnum": grp_shnum,
        "notes": "ET_REL with SHT_GROUP (GRP_COMDAT) referencing member section .text._Z3foov",
    })

    # 10. Valid ET_DYN with BOTH 4-byte aligned SHT_NOTE/PT_NOTE and 8-byte aligned .note.gnu.property SHT_NOTE/PT_NOTE
    note4_a = pack_note(b"GNU\x00", struct.pack("<III", 0, 5, 15), 3, align=4)  # 28B (4B-aligned, non-8B-aligned!)
    note4_b = pack_note(b"HEATHER\x00", b"ok\x00", 1, align=4)  # 12+8+3+1 = 24B
    note4_sec = note4_a + note4_b
    # 8-byte aligned .note.gnu.property: clean 16B x86 IBT+SHSTK GNU property + 8B-aligned Heather note (5B name + 4B desc -> exercises 8B name & desc padding!)
    note8_a = pack_note(b"GNU\x00", struct.pack("<IIII", 0xC0000002, 4, 3, 0), 5, align=8)
    note8_b = pack_note(b"HTHR\x00", b"v1\x00\x00", 1, align=8)  # 12+5=17->24, +4=28->32 (fails under align=4!)
    note8_sec = note8_a + note8_b
    shstr_notes = b"\x00.text\x00.note.gnu.build-id\x00.note.gnu.property\x00.shstrtab\x00"
    n_phoff = 64
    n_phnum = 3
    n_text_off = align_up(n_phoff + n_phnum * 56, 16)
    n_pad0 = n_text_off - (n_phoff + n_phnum * 56)
    n_note4_off = align_up(n_text_off + len(TINY_CODE), 4)
    n_pad1 = n_note4_off - (n_text_off + len(TINY_CODE))
    n_note8_off = align_up(n_note4_off + len(note4_sec), 8)
    n_pad2 = n_note8_off - (n_note4_off + len(note4_sec))
    n_shstr_off = n_note8_off + len(note8_sec)
    n_shoff = align_up(n_shstr_off + len(shstr_notes), 8)
    n_pad3 = n_shoff - (n_shstr_off + len(shstr_notes))
    n_shnum = 5
    n_load_end = n_note8_off + len(note8_sec)
    valid_notes = (
        pack_ehdr(
            e_type=3,
            e_machine=62,
            e_entry=0x1000 + n_text_off,
            e_phoff=n_phoff,
            e_shoff=n_shoff,
            e_phentsize=56,
            e_phnum=n_phnum,
            e_shentsize=64,
            e_shnum=n_shnum,
            e_shstrndx=4,
        )
        + pack_phdr(p_type=1, p_flags=5, p_offset=0, p_vaddr=0x1000, p_paddr=0x1000, p_filesz=n_load_end, p_memsz=n_load_end, p_align=4096)
        + pack_phdr(p_type=4, p_flags=4, p_offset=n_note4_off, p_vaddr=0x1000 + n_note4_off, p_paddr=0x1000 + n_note4_off, p_filesz=len(note4_sec), p_memsz=len(note4_sec), p_align=4)
        + pack_phdr(p_type=4, p_flags=4, p_offset=n_note8_off, p_vaddr=0x1000 + n_note8_off, p_paddr=0x1000 + n_note8_off, p_filesz=len(note8_sec), p_memsz=len(note8_sec), p_align=8)
        + b"\x00" * n_pad0
        + TINY_CODE
        + b"\x00" * n_pad1
        + note4_sec
        + b"\x00" * n_pad2
        + note8_sec
        + shstr_notes
        + b"\x00" * n_pad3
        + pack_shdr()  # 0: SHT_NULL
        + pack_shdr(sh_name=1, sh_type=1, sh_flags=6, sh_addr=0x1000 + n_text_off, sh_offset=n_text_off, sh_size=len(TINY_CODE), sh_addralign=16)
        + pack_shdr(sh_name=7, sh_type=7, sh_flags=2, sh_addr=0x1000 + n_note4_off, sh_offset=n_note4_off, sh_size=len(note4_sec), sh_addralign=4)
        + pack_shdr(sh_name=26, sh_type=7, sh_flags=2, sh_addr=0x1000 + n_note8_off, sh_offset=n_note8_off, sh_size=len(note8_sec), sh_addralign=8)
        + pack_shdr(sh_name=45, sh_type=3, sh_offset=n_shstr_off, sh_size=len(shstr_notes), sh_addralign=1)
    )
    records.append({
        "path": write_fixture("valid", "valid_notes_4_and_8.elf", valid_notes),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 3,
        "expected_e_machine": 62,
        "expected_phnum": n_phnum,
        "expected_shnum": n_shnum,
        "notes": "ET_DYN with 4-byte aligned SHT_NOTE/PT_NOTE (2 notes) and 8-byte aligned .note.gnu.property (2 notes)",
    })

    # 11. Valid AArch64 ET_REL object with .text, .symtab, .strtab, .rela.text (R_AARCH64_CALL26=283)
    aarch64_fn = b"\x00\x00\x80\xd2\xc0\x03\x5f\xd6"  # mov x0, #0; ret
    shstr_a64 = b"\x00.text\x00.symtab\x00.strtab\x00.rela.text\x00.shstrtab\x00"
    strtab_a64 = b"\x00foo\x00"
    symtab_a64 = (
        pack_sym(st_name=0, st_info=0, st_shndx=0)
        + pack_sym(st_name=1, st_info=0x12, st_shndx=1, st_value=0, st_size=len(aarch64_fn))
    )
    rela_a64 = pack_rela(r_offset=0, r_sym=1, r_type=283, r_addend=0)
    a64_shnum = 6
    a64_text_off = 64 + a64_shnum * 64
    a64_sym_off = a64_text_off + len(aarch64_fn)
    a64_str_off = a64_sym_off + len(symtab_a64)
    a64_rela_off = a64_str_off + len(strtab_a64)
    a64_shstr_off = a64_rela_off + len(rela_a64)
    valid_aarch64_obj = (
        pack_ehdr(
            e_type=1,
            e_machine=183,
            e_shoff=64,
            e_shentsize=64,
            e_shnum=a64_shnum,
            e_shstrndx=5,
        )
        + pack_shdr()
        + pack_shdr(sh_name=1, sh_type=1, sh_flags=6, sh_offset=a64_text_off, sh_size=len(aarch64_fn), sh_addralign=4)
        + pack_shdr(sh_name=7, sh_type=2, sh_offset=a64_sym_off, sh_size=len(symtab_a64), sh_link=3, sh_info=1, sh_addralign=8, sh_entsize=24)
        + pack_shdr(sh_name=15, sh_type=3, sh_offset=a64_str_off, sh_size=len(strtab_a64), sh_addralign=1)
        + pack_shdr(sh_name=23, sh_type=4, sh_flags=0x40, sh_offset=a64_rela_off, sh_size=len(rela_a64), sh_link=2, sh_info=1, sh_addralign=8, sh_entsize=24)
        + pack_shdr(sh_name=34, sh_type=3, sh_offset=a64_shstr_off, sh_size=len(shstr_a64), sh_addralign=1)
        + aarch64_fn
        + symtab_a64
        + strtab_a64
        + rela_a64
        + shstr_a64
    )
    records.append({
        "path": write_fixture("valid", "valid_aarch64_obj.o", valid_aarch64_obj),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 1,
        "expected_e_machine": 183,
        "expected_phnum": 0,
        "expected_shnum": a64_shnum,
        "notes": "EM_AARCH64 (183) ET_REL object with .text, .symtab, .strtab, and R_AARCH64_CALL26 SHT_RELA",
    })

    # 12. Valid AArch64 64 KiB page-aligned static PIE with PT_LOAD + PT_DYNAMIC + PT_NOTE + PT_GNU_STACK (sectionless)
    aarch64_exit = b"\xa8\x0b\x80\xd2\x00\x00\x80\xd2\x01\x00\x00\xd4"  # mov x8, #93; mov x0, #0; svc #0
    a64_dyn = pack_dyn(d_tag=0x6FFFFFFB, d_val=0x08000000) + pack_dyn(d_tag=0, d_val=0)  # DT_FLAGS_1=DF_1_PIE, DT_NULL
    a64_note = pack_note(b"GNU\x00", b"\x01\x23\x45\x67\x89\xab\xcd\xef", 3, align=4)
    a64_phnum = 4
    a64_code_off = 64 + a64_phnum * 56  # 288 = 0x120
    a64_dyn_off = align_up(a64_code_off + len(aarch64_exit), 8)
    a64_dyn_pad = a64_dyn_off - (a64_code_off + len(aarch64_exit))
    a64_note_off = a64_dyn_off + len(a64_dyn)
    a64_total = a64_note_off + len(a64_note)
    a64_base = 0x10000  # 64 KiB page base
    valid_aarch64_pie = (
        pack_ehdr(
            e_type=3,
            e_machine=183,
            e_entry=a64_base + a64_code_off,
            e_phoff=64,
            e_phentsize=56,
            e_phnum=a64_phnum,
        )
        + pack_phdr(p_type=1, p_flags=5, p_offset=0, p_vaddr=a64_base, p_paddr=a64_base, p_filesz=a64_total, p_memsz=a64_total, p_align=0x10000)
        + pack_phdr(p_type=2, p_flags=6, p_offset=a64_dyn_off, p_vaddr=a64_base + a64_dyn_off, p_paddr=a64_base + a64_dyn_off, p_filesz=len(a64_dyn), p_memsz=len(a64_dyn), p_align=8)
        + pack_phdr(p_type=4, p_flags=4, p_offset=a64_note_off, p_vaddr=a64_base + a64_note_off, p_paddr=a64_base + a64_note_off, p_filesz=len(a64_note), p_memsz=len(a64_note), p_align=4)
        + pack_phdr(p_type=0x6474E551, p_flags=6, p_offset=0, p_vaddr=0, p_paddr=0, p_filesz=0, p_memsz=0, p_align=16)
        + aarch64_exit
        + b"\x00" * a64_dyn_pad
        + a64_dyn
        + a64_note
    )
    records.append({
        "path": write_fixture("valid", "valid_aarch64_64k_pie.elf", valid_aarch64_pie),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 3,
        "expected_e_machine": 183,
        "expected_phnum": a64_phnum,
        "expected_shnum": 0,
        "notes": "EM_AARCH64 64 KiB page-aligned static PIE with PT_DYNAMIC, PT_NOTE (sectionless fallback), and PT_GNU_STACK",
    })

    # 13. Valid RISC-V 64 ET_EXEC with EF_RISCV_RVC | EF_RISCV_FLOAT_ABI_DOUBLE (e_flags=5)
    riscv64_exit = b"\x93\x08\xd0\x05\x13\x05\x00\x00\x73\x00\x00\x00"  # li a7, 93; li a0, 0; ecall
    rv_code_off = 64 + 56
    rv_entry = 0x10000 + rv_code_off
    valid_riscv64_exec = (
        pack_ehdr(
            e_type=2,
            e_machine=243,
            e_flags=5,
            e_entry=rv_entry,
            e_phoff=64,
            e_phentsize=56,
            e_phnum=1,
        )
        + pack_phdr(p_type=1, p_flags=5, p_offset=rv_code_off, p_vaddr=rv_entry, p_paddr=rv_entry, p_filesz=len(riscv64_exit), p_memsz=len(riscv64_exit), p_align=4096)
        + riscv64_exit
    )
    records.append({
        "path": write_fixture("valid", "valid_riscv64_exec.elf", valid_riscv64_exec),
        "origin": "synthetic (generate_edge_cases.py)",
        "license": "MIT OR Apache-2.0",
        "expected_valid": True,
        "expected_error": 0,
        "expected_e_type": 2,
        "expected_e_machine": 243,
        "expected_phnum": 1,
        "expected_shnum": 0,
        "notes": "EM_RISCV (243) ET_EXEC with e_flags=5 (EF_RISCV_RVC | EF_RISCV_FLOAT_ABI_DOUBLE) and RX PT_LOAD",
    })

    return records, minimal_exec


def build_malformed_fixtures(minimal_exec):
    cases = [
        ("bad_empty.bin", b"", 1, "0-byte empty file (truncated header)"),
        ("bad_truncated_63.bin", minimal_exec[:63], 1, "63-byte truncated ELF64 header"),
        ("bad_magic.bin", b"\x7eELF" + minimal_exec[4:], 2, "Corrupted EI_MAG0 (0x7e instead of 0x7f)"),
        ("bad_class_32.bin", pack_ehdr(ei_class=1), 3, "ELFCLASS32 (1) rejected by ELF64 parser"),
        ("bad_data_msb.bin", pack_ehdr(ei_data=2), 4, "ELFDATA2MSB (2) rejected by little-endian parser"),
        ("bad_ident_version.bin", pack_ehdr(ei_version=2), 5, "Invalid e_ident[EI_VERSION]=2"),
        ("bad_e_version.bin", pack_ehdr(e_version=2), 5, "Invalid e_version=2"),
        ("bad_ehsize_63.bin", pack_ehdr(e_ehsize=63), 6, "e_ehsize=63 < EHDR_SIZE (64)"),
        ("bad_phentsize_40.bin", pack_ehdr(e_phoff=64, e_phentsize=40, e_phnum=1) + b"\x00" * 64, 7, "e_phnum=1 with e_phentsize=40 < 56"),
        ("bad_phdr_table_oob.bin", pack_ehdr(e_phoff=64, e_phentsize=56, e_phnum=2) + b"\x00" * 56, 8, "Program header table extends past EOF (176 > 120)"),
        ("bad_phdr_offset_overflow.bin", pack_ehdr(e_phoff=0xFFFFFFFFFFFFFFE0, e_phentsize=56, e_phnum=1) + b"\x00" * 64, 8, "e_phoff near UINT64_MAX (overflow trap)"),
        ("bad_shentsize_48.bin", pack_ehdr(e_shoff=64, e_shentsize=48, e_shnum=1) + b"\x00" * 64, 9, "e_shnum=1 with e_shentsize=48 < 64"),
        ("bad_shdr_table_oob.bin", pack_ehdr(e_shoff=64, e_shentsize=64, e_shnum=2) + b"\x00" * 64, 10, "Section header table extends past EOF (192 > 128)"),
        ("bad_shdr_offset_overflow.bin", pack_ehdr(e_shoff=0xFFFFFFFFFFFFFFC0, e_shentsize=64, e_shnum=1) + b"\x00" * 64, 10, "e_shoff near UINT64_MAX (overflow trap)"),
        ("bad_shstrndx_oob.bin", pack_ehdr(e_shoff=64, e_shentsize=64, e_shnum=2, e_shstrndx=5) + pack_shdr() * 2, 11, "e_shstrndx=5 >= e_shnum=2"),
        ("bad_shstrndx_nonzero_when_empty.bin", pack_ehdr(e_shnum=0, e_shstrndx=1), 11, "e_shstrndx=1 when e_shnum=0"),
        (
            "bad_shn_xindex_link_oob.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=2, e_shstrndx=0xFFFF)
            + pack_shdr(sh_link=5)
            + pack_shdr(),
            11,
            "e_shstrndx=SHN_XINDEX (0xffff) with shdr[0].sh_link=5 >= e_shnum=2",
        ),
        (
            "bad_pt_load_filesz_gt_memsz.bin",
            pack_ehdr(e_phoff=64, e_phentsize=56, e_phnum=1)
            + pack_phdr(p_type=1, p_flags=5, p_offset=120, p_vaddr=0x400078, p_filesz=16, p_memsz=8, p_align=4096)
            + b"\x00" * 16,
            12,
            "PT_LOAD has p_filesz (16) > p_memsz (8)",
        ),
        (
            "bad_pt_load_oob.bin",
            pack_ehdr(e_phoff=64, e_phentsize=56, e_phnum=1)
            + pack_phdr(p_type=1, p_flags=5, p_offset=120, p_vaddr=0x400078, p_filesz=32, p_memsz=32, p_align=4096)
            + b"\x00" * 16,
            12,
            "PT_LOAD p_offset + p_filesz extends past EOF",
        ),
        (
            "bad_pt_load_non_pow2_align.bin",
            pack_ehdr(e_phoff=64, e_phentsize=56, e_phnum=1)
            + pack_phdr(p_type=1, p_flags=5, p_offset=120, p_vaddr=0x400078, p_filesz=9, p_memsz=9, p_align=3)
            + TINY_CODE,
            12,
            "PT_LOAD p_align=3 is not a power of two",
        ),
        (
            "bad_pt_load_misaligned_vaddr.bin",
            pack_ehdr(e_phoff=64, e_phentsize=56, e_phnum=1)
            + pack_phdr(p_type=1, p_flags=5, p_offset=120, p_vaddr=0x400079, p_filesz=9, p_memsz=9, p_align=4096)
            + TINY_CODE,
            12,
            "PT_LOAD p_offset % p_align != p_vaddr % p_align (120 != 121 mod 4096)",
        ),
        (
            "bad_pt_note_oob.bin",
            pack_ehdr(e_phoff=64, e_phentsize=56, e_phnum=1)
            + pack_phdr(p_type=4, p_flags=4, p_offset=120, p_vaddr=0, p_filesz=32, p_memsz=32, p_align=4)
            + b"\x00" * 8,
            13,
            "Non-PT_LOAD PT_NOTE with p_filesz=32 extends past EOF",
        ),
        (
            "bad_shdr_non_pow2_align.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=2, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=1, sh_offset=192, sh_size=4, sh_addralign=6)
            + b"\x00" * 4,
            14,
            "Section sh_addralign=6 is not a power of two",
        ),
        (
            "bad_shdr_progbits_oob.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=2, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=1, sh_offset=192, sh_size=32, sh_addralign=8)
            + b"\x00" * 8,
            15,
            "SHT_PROGBITS sh_offset + sh_size extends past EOF",
        ),
        (
            "bad_shdr_overflow.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=2, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=1, sh_offset=0xFFFFFFFFFFFFFF00, sh_size=0x200, sh_addralign=8),
            15,
            "SHT_PROGBITS sh_offset + sh_size wraps u64 (overflow trap)",
        ),
    ]

    deep_cases = [
        (
            "bad_deep_symtab_size.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=3, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=2, sh_offset=256, sh_size=24, sh_link=2, sh_info=1, sh_addralign=8, sh_entsize=16)
            + pack_shdr(sh_type=3, sh_offset=280, sh_size=1, sh_addralign=1)
            + b"\x00" * 24
            + b"\x00",
            16,
            "SHT_SYMTAB has sh_entsize=16 < 24 (base-valid, deep ERR_BAD_SYMTAB_SIZE)",
        ),
        (
            "bad_deep_symtab_link.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=3, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=2, sh_offset=256, sh_size=24, sh_link=2, sh_info=1, sh_addralign=8, sh_entsize=24)
            + pack_shdr(sh_type=1, sh_offset=280, sh_size=1, sh_addralign=1)
            + pack_sym()
            + b"\x00",
            17,
            "SHT_SYMTAB sh_link=2 points to SHT_PROGBITS instead of SHT_STRTAB (base-valid, deep ERR_BAD_SYMTAB_LINK)",
        ),
        (
            "bad_deep_sym_name.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=3, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=2, sh_offset=256, sh_size=48, sh_link=2, sh_info=1, sh_addralign=8, sh_entsize=24)
            + pack_shdr(sh_type=3, sh_offset=304, sh_size=4, sh_addralign=1)
            + pack_sym(st_name=0)
            + pack_sym(st_name=1, st_info=0x12)
            + b"\x00abc",
            18,
            "SHT_SYMTAB symbol st_name=1 is not NUL-terminated inside linked SHT_STRTAB (base-valid, deep ERR_BAD_SYM_NAME)",
        ),
        (
            "bad_deep_rela_size.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=3, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=1, sh_offset=256, sh_size=len(TINY_CODE), sh_addralign=16)
            + pack_shdr(sh_type=4, sh_offset=256 + len(TINY_CODE), sh_size=20, sh_link=0, sh_info=1, sh_addralign=8, sh_entsize=24)
            + TINY_CODE
            + b"\x00" * 20,
            19,
            "SHT_RELA has sh_size=20 not divisible by sh_entsize=24 (base-valid, deep ERR_BAD_RELA_SIZE)",
        ),
        (
            "bad_deep_rela_link.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=3, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=1, sh_offset=256, sh_size=len(TINY_CODE), sh_addralign=16)
            + pack_shdr(sh_type=4, sh_offset=256 + len(TINY_CODE), sh_size=24, sh_link=1, sh_info=1, sh_addralign=8, sh_entsize=24)
            + TINY_CODE
            + pack_rela(),
            20,
            "SHT_RELA sh_link=1 points to SHT_PROGBITS instead of SHT_SYMTAB/SHT_DYNSYM (base-valid, deep ERR_BAD_RELA_LINK)",
        ),
        (
            "bad_deep_rela_sym.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=5, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=1, sh_offset=384, sh_size=len(TINY_CODE), sh_addralign=16)
            + pack_shdr(sh_type=3, sh_offset=384 + len(TINY_CODE), sh_size=5, sh_addralign=1)
            + pack_shdr(sh_type=2, sh_offset=384 + len(TINY_CODE) + 5, sh_size=48, sh_link=2, sh_info=1, sh_addralign=8, sh_entsize=24)
            + pack_shdr(sh_type=4, sh_offset=384 + len(TINY_CODE) + 5 + 48, sh_size=24, sh_link=3, sh_info=1, sh_addralign=8, sh_entsize=24)
            + TINY_CODE
            + b"\x00foo\x00"
            + pack_sym(st_name=0)
            + pack_sym(st_name=1, st_info=0x12)
            + pack_rela(r_offset=0, r_sym=5, r_type=2, r_addend=0),
            21,
            "SHT_RELA entry references symbol index 5 >= symtab count 2 (base-valid, deep ERR_BAD_RELA_SYM)",
        ),
        (
            "bad_deep_dynamic.bin",
            pack_ehdr(e_type=3, e_phoff=64, e_phentsize=56, e_phnum=1, e_shnum=0)
            + pack_phdr(p_type=2, p_flags=6, p_offset=120, p_vaddr=0x1078, p_paddr=0x1078, p_filesz=20, p_memsz=20, p_align=8)
            + b"\x00" * 20,
            22,
            "PT_DYNAMIC has p_filesz=20 not divisible by 16 (base-valid, deep ERR_BAD_DYNAMIC)",
        ),
        (
            "bad_deep_pt_dynamic_oob.bin",
            pack_ehdr(e_type=3, e_phoff=64, e_phentsize=56, e_phnum=1, e_shnum=0)
            + pack_phdr(p_type=2, p_flags=6, p_offset=0x1000, p_vaddr=0x1000, p_paddr=0x1000, p_filesz=0, p_memsz=0, p_align=8),
            22,
            "PT_DYNAMIC has p_filesz=0 with p_offset=0x1000 past EOF (base-valid, deep ERR_BAD_DYNAMIC)",
        ),
        (
            "bad_deep_shndx.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=4, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=2, sh_offset=320, sh_size=48, sh_link=2, sh_info=1, sh_addralign=8, sh_entsize=24)
            + pack_shdr(sh_type=3, sh_offset=368, sh_size=5, sh_addralign=1)
            + pack_shdr(sh_type=18, sh_offset=373, sh_size=4, sh_link=1, sh_addralign=4, sh_entsize=4)
            + pack_sym()
            + pack_sym(st_name=1, st_info=0x12)
            + b"\x00foo\x00"
            + struct.pack("<I", 0),
            23,
            "SHT_SYMTAB_SHNDX entry count 1 != linked SHT_SYMTAB symbol count 2 (base-valid, deep ERR_BAD_SHNDX)",
        ),
        (
            "bad_deep_sht_note_trunc.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=2, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=7, sh_offset=192, sh_size=16, sh_addralign=4)
            + struct.pack("<III", 4, 16, 3)
            + b"GNU\x00",
            24,
            "SHT_NOTE descriptor truncated past section size (base-valid, deep ERR_BAD_NOTE)",
        ),
        (
            "bad_deep_pt_note_oob.bin",
            pack_ehdr(e_type=3, e_phoff=64, e_phentsize=56, e_phnum=1, e_shnum=0)
            + pack_phdr(p_type=4, p_flags=4, p_offset=0x1000, p_vaddr=0, p_paddr=0, p_filesz=0, p_memsz=0, p_align=4),
            24,
            "PT_NOTE has p_filesz=0 with p_offset=0x1000 past EOF (base-valid, deep ERR_BAD_NOTE)",
        ),
        (
            "bad_deep_group_size.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=4, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=17, sh_offset=320, sh_size=2, sh_link=2, sh_info=0, sh_addralign=4, sh_entsize=4)
            + pack_shdr(sh_type=2, sh_offset=322, sh_size=24, sh_link=3, sh_info=1, sh_addralign=8, sh_entsize=24)
            + pack_shdr(sh_type=3, sh_offset=346, sh_size=1, sh_addralign=1)
            + b"\x01\x00"
            + pack_sym()
            + b"\x00",
            25,
            "SHT_GROUP has sh_size=2 < 4 (base-valid, deep ERR_BAD_GROUP)",
        ),
        (
            "bad_deep_group_member_oob.bin",
            pack_ehdr(e_type=1, e_shoff=64, e_shentsize=64, e_shnum=4, e_shstrndx=0)
            + pack_shdr()
            + pack_shdr(sh_type=17, sh_offset=320, sh_size=8, sh_link=2, sh_info=0, sh_addralign=4, sh_entsize=4)
            + pack_shdr(sh_type=2, sh_offset=328, sh_size=24, sh_link=3, sh_info=1, sh_addralign=8, sh_entsize=24)
            + pack_shdr(sh_type=3, sh_offset=352, sh_size=1, sh_addralign=1)
            + struct.pack("<II", 1, 99)
            + pack_sym()
            + b"\x00",
            25,
            "SHT_GROUP member section index 99 >= e_shnum=4 (base-valid, deep ERR_BAD_GROUP)",
        ),
    ]

    records = []
    for name, data, err, notes in cases:
        records.append({
            "path": write_fixture("malformed", name, data),
            "origin": "synthetic (generate_edge_cases.py)",
            "license": "MIT OR Apache-2.0",
            "expected_valid": False,
            "expected_error": err,
            "expected_deep_error": err,
            "expected_e_type": None,
            "expected_e_machine": None,
            "expected_phnum": None,
            "expected_shnum": None,
            "notes": notes,
        })
    for name, data, deep_err, notes in deep_cases:
        records.append({
            "path": write_fixture("malformed", name, data),
            "origin": "synthetic (generate_edge_cases.py)",
            "license": "MIT OR Apache-2.0",
            "expected_valid": False,
            "expected_error": 0,
            "expected_deep_error": deep_err,
            "expected_e_type": None,
            "expected_e_machine": None,
            "expected_phnum": None,
            "expected_shnum": None,
            "notes": notes,
        })
    return records


def build_upstream_records():
    goblin = "m4b/goblin@2d6ad8f4e7cbe147a820cc18c1e9dd6dddc4c7ad"
    rustelf = "cole14/rust-elf@5702acc510d616aff43bfe37b0d0764d2cba899a"
    golang = "golang/go@d8a24c1c9c551029d7e96bede05c9824b3d5a9aa"

    specs = [
        ("upstream/goblin/hello.so", goblin, "MIT", True, 0, "ELF64 x86-64 shared object (ET_DYN) with GNU hash"),
        ("upstream/goblin/hello32.so", goblin, "MIT", False, 3, "ELF32 shared object (negative control: ELFCLASS32)"),
        ("upstream/goblin/lib64.so", goblin, "MIT", True, 0, "ELF64 x86-64 shared object (ET_DYN) with symbol versioning"),
        ("upstream/goblin/prog64", goblin, "MIT", True, 0, "ELF64 x86-64 PIE executable (ET_DYN) with symbol versioning"),
        ("upstream/rust-elf/basic.x86_64", rustelf, "MIT OR Apache-2.0", True, 0, "ELF64 x86-64 Linux ET_EXEC"),
        ("upstream/rust-elf/stripped.x86_64.so", rustelf, "MIT OR Apache-2.0", True, 0, "Stripped ELF64 x86-64 shared object (ET_DYN)"),
        ("upstream/rust-elf/symver.aarch64.so", rustelf, "MIT OR Apache-2.0", True, 0, "ELF64 AArch64 shared object (ET_DYN, EM_AARCH64=183)"),
        ("upstream/rust-elf/symver.riscv64.so", rustelf, "MIT OR Apache-2.0", True, 0, "ELF64 RISC-V shared object (ET_DYN, EM_RISCV=243)"),
        ("upstream/golang/gcc-amd64-linux-exec", golang, "BSD-3-Clause", True, 0, "GCC ELF64 x86-64 Linux ET_EXEC"),
        ("upstream/golang/gcc-riscv64-linux-exec", golang, "BSD-3-Clause", True, 0, "GCC ELF64 RISC-V Linux ET_EXEC"),
        ("upstream/golang/go-relocation-test-gcc441-x86-64.obj", golang, "BSD-3-Clause", True, 0, "GCC ELF64 x86-64 ET_REL with SHT_RELA"),
        ("upstream/golang/go-relocation-test-gcc482-aarch64.obj", golang, "BSD-3-Clause", True, 0, "GCC ELF64 AArch64 ET_REL"),
        ("upstream/golang/go-relocation-test-gcc720-riscv64.obj", golang, "BSD-3-Clause", True, 0, "GCC ELF64 RISC-V ET_REL"),
        ("upstream/golang/gcc-amd64-openbsd-debug-with-rela.obj", golang, "BSD-3-Clause", True, 0, "GCC ELF64 x86-64 OpenBSD ET_REL with DWARF and SHT_RELA"),
        ("upstream/golang/compressed-64.obj", golang, "BSD-3-Clause", True, 0, "ELF64 x86-64 ET_REL with SHF_COMPRESSED debug sections"),
        ("upstream/golang/gcc-386-freebsd-exec", golang, "BSD-3-Clause", False, 3, "ELF32 i386 FreeBSD executable (negative control: ELFCLASS32)"),
        ("upstream/golang/go-relocation-test-gcc531-s390x.obj", golang, "BSD-3-Clause", False, 4, "ELF64 big-endian s390x object (negative control: ELFDATA2MSB)"),
    ]

    records = []
    for rel, origin, lic, valid, err, notes in specs:
        full = os.path.join(ROOT, rel)
        with open(full, "rb") as f:
            data = f.read()
        if valid:
            e_type, e_machine, _ver, _entry, _phoff, _shoff, _flags, _ehsize, _phent, e_phnum, _shent, e_shnum, _shstr = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
        else:
            e_type = e_machine = e_phnum = e_shnum = None
        records.append({
            "path": rel,
            "origin": origin,
            "license": lic,
            "expected_valid": valid,
            "expected_error": err,
            "expected_deep_error": err,
            "expected_e_type": e_type,
            "expected_e_machine": e_machine,
            "expected_phnum": e_phnum,
            "expected_shnum": e_shnum,
            "notes": notes,
        })
    return records


def main():
    valid_records, minimal_exec = build_valid_fixtures()
    for rec in valid_records:
        rec["expected_deep_error"] = 0
    malformed_records = build_malformed_fixtures(minimal_exec)
    upstream_records = build_upstream_records()

    manifest = {
        "schema_version": 1,
        "error_codes": {
            "0": "ERR_OK",
            "1": "ERR_TRUNCATED_HEADER",
            "2": "ERR_BAD_MAGIC",
            "3": "ERR_BAD_CLASS",
            "4": "ERR_BAD_DATA",
            "5": "ERR_BAD_VERSION",
            "6": "ERR_BAD_EHSIZE",
            "7": "ERR_BAD_PHENTSIZE",
            "8": "ERR_PHDR_TABLE_OOB",
            "9": "ERR_BAD_SHENTSIZE",
            "10": "ERR_SHDR_TABLE_OOB",
            "11": "ERR_BAD_SHSTRNDX",
            "12": "ERR_BAD_PT_LOAD",
            "13": "ERR_BAD_PHDR_OOB",
            "14": "ERR_BAD_SHDR_ALIGN",
            "15": "ERR_BAD_SHDR_OOB",
            "16": "ERR_BAD_SYMTAB_SIZE",
            "17": "ERR_BAD_SYMTAB_LINK",
            "18": "ERR_BAD_SYM_NAME",
            "19": "ERR_BAD_RELA_SIZE",
            "20": "ERR_BAD_RELA_LINK",
            "21": "ERR_BAD_RELA_SYM",
            "22": "ERR_BAD_DYNAMIC",
            "23": "ERR_BAD_SHNDX",
            "24": "ERR_BAD_NOTE",
            "25": "ERR_BAD_GROUP",
        },
        "fixtures": upstream_records + valid_records + malformed_records,
    }
    manifest_path = os.path.join(ROOT, "manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")

    print(
        f"Generated {len(valid_records)} valid synthetic, {len(malformed_records)} malformed synthetic, "
        f"and cataloged {len(upstream_records)} upstream fixtures ({len(manifest['fixtures'])} total)."
    )


if __name__ == "__main__":
    main()
