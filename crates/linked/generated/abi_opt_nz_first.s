# Heather `owned fn` linked_abi_demo::abi_opt_nz_first, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program and direct System V entry bytes are certified by abi_opt_nz_first_certificate.hthr.
# signature: abi_opt_nz_first(xs: &[u64], fallback: u64) -> u64
# C: uint64_t abi_opt_nz_first(const uint64_t *xs, uint64_t xs_len, uint64_t fallback);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 112 bytes below the return address (the shim's 0 and the entry's room 112); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`linked_abi_demo_abi_opt_nz_first_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# source: public System V entry (`linked_abi_demo_abi_opt_nz_first_source_sysv_entry`) at the declared input and output encoders
# abi: (&[Option<u64, niche=0>], Option<u64, niche=0>) -> Option<u64, niche=0>
	.intel_syntax noprefix
	.text
	.globl abi_opt_nz_first
	.type abi_opt_nz_first, @function
	.p2align 4
abi_opt_nz_first:
.Labi_opt_nz_first_program:
.Labi_opt_nz_first_entry:
	.byte 0x48, 0x89, 0xf1, 0x4d, 0x31, 0xc0, 0x49, 0x39, 0xc8, 0x73, 0x11, 0x48, 0x83, 0xc1, 0xff, 0x4c
	.byte 0x8b, 0x04, 0xcf, 0x4d, 0x85, 0xc0, 0x49, 0x0f, 0x45, 0xd0, 0xeb, 0xe7, 0x48, 0x89, 0xd6, 0x48
	.byte 0x89, 0xf0, 0xc3, 0x48, 0x31, 0xc0, 0xc3
	.size abi_opt_nz_first, .-abi_opt_nz_first
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
