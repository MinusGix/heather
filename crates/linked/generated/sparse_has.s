# Heather `owned fn` sparse_native::sparse_has, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program and direct System V entry bytes are certified by sparse_has_certificate.hthr.
# signature: sparse_has(dense: &[u64], sparse: &[u64], n: u64, x: u64) -> u64
# C: uint64_t sparse_has(const uint64_t *dense, uint64_t dense_len, const uint64_t *sparse, uint64_t sparse_len, uint64_t n, uint64_t x);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 112 bytes below the return address (the shim's 0 and the entry's room 112); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`sparse_native_sparse_has_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# source: public System V entry (`sparse_native_sparse_has_source_sysv_entry`) at the declared input and output encoders
	.intel_syntax noprefix
	.text
	.globl sparse_has
	.type sparse_has, @function
	.p2align 4
sparse_has:
.Lsparse_has_program:
.Lsparse_has_entry:
	.byte 0x49, 0x39, 0xc9, 0x73, 0x22, 0x4a, 0x8b, 0x0c, 0xca, 0x4c, 0x39, 0xc1, 0x73, 0x14, 0x48, 0x39
	.byte 0xf1, 0x73, 0x0f, 0x4c, 0x39, 0x0c, 0xcf, 0x40, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x94, 0xc0
	.byte 0xeb, 0x03, 0x48, 0x31, 0xc0, 0xeb, 0x03, 0x48, 0x31, 0xc0, 0xc3
	.size sparse_has, .-sparse_has
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
