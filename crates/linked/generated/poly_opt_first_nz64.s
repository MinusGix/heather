# Heather `owned fn` poly_containers_native::poly_opt_first_nz64, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program and direct System V entry bytes are certified by poly_opt_first_nz64_certificate.hthr.
# signature: poly_opt_first_nz64(xs: &[u64], fallback: u64) -> u64
# C: uint64_t poly_opt_first_nz64(const uint64_t *xs, uint64_t xs_len, uint64_t fallback);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 312 bytes below the return address (the shim's 0 and the entry's room 312); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`poly_containers_native_poly_opt_first_nz64_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# source: public System V entry (`poly_containers_native_poly_opt_first_nz64_source_sysv_entry`) at the declared input and output encoders
# abi: (&[Option<u64, niche=0>], Option<u64, niche=0>) -> Option<u64, niche=0>
	.intel_syntax noprefix
	.text
	.globl poly_opt_first_nz64
	.type poly_opt_first_nz64, @function
	.p2align 4
poly_opt_first_nz64:
.Lpoly_opt_first_nz64_program:
.Lpoly_opt_first_nz64_entry:
	.byte 0x48, 0x89, 0xf1, 0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0xeb, 0x25, 0x4e, 0x8b, 0x14, 0xc7, 0x4d
	.byte 0x85, 0xc9, 0x75, 0x18, 0x4d, 0x85, 0xd2, 0x75, 0x05, 0x4d, 0x31, 0xd2, 0xeb, 0x09, 0x4c, 0x89
	.byte 0xd2, 0x41, 0xba, 0x01, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xd1, 0xeb, 0x00, 0x49, 0x83, 0xc0, 0x01
	.byte 0x49, 0x39, 0xc8, 0x72, 0xd6, 0x48, 0x89, 0xd6, 0x48, 0x89, 0xf0, 0xc3, 0x48, 0x31, 0xc0, 0xc3
	.size poly_opt_first_nz64, .-poly_opt_first_nz64
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
