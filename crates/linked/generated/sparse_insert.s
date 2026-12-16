# Heather `owned fn` sparse_native::sparse_insert, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program and direct System V entry bytes are certified by sparse_insert_certificate.hthr.
# signature: sparse_insert(dense: &mut [u64], sparse: &mut [u64], n: u64, x: u64) -> u64
# C: uint64_t sparse_insert(uint64_t *dense, uint64_t dense_len, uint64_t *sparse, uint64_t sparse_len, uint64_t n, uint64_t x);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 336 bytes below the return address (the shim's 0 and the entry's room 336); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`sparse_native_sparse_insert_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# source: public System V entry (`sparse_native_sparse_insert_source_sysv_entry`) at the declared input and output encoders
	.intel_syntax noprefix
	.text
	.globl sparse_insert
	.type sparse_insert, @function
	.p2align 4
sparse_insert:
.Lsparse_insert_program:
.Lsparse_insert_entry:
	.byte 0x49, 0x39, 0xc9, 0x73, 0x50, 0x4c, 0x89, 0xc9, 0x48, 0xc1, 0xe1, 0x03, 0x4c, 0x8d, 0x14, 0x0a
	.byte 0x4d, 0x8b, 0x12, 0x4d, 0x39, 0xc2, 0x73, 0x1a, 0x49, 0x39, 0xf2, 0x73, 0x10, 0x4e, 0x39, 0x0c
	.byte 0xd7, 0x41, 0xba, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x94, 0xc2, 0xeb, 0x03, 0x4d, 0x31, 0xd2
	.byte 0xeb, 0x03, 0x4d, 0x31, 0xd2, 0x49, 0x83, 0xfa, 0x01, 0x74, 0x18, 0x49, 0x39, 0xf0, 0x73, 0x13
	.byte 0x4a, 0x8d, 0x3c, 0xc7, 0x4c, 0x89, 0x0f, 0x48, 0x01, 0xca, 0x4c, 0x89, 0x02, 0x49, 0x83, 0xc0
	.byte 0x01, 0xeb, 0x00, 0xeb, 0x00, 0x4c, 0x89, 0xc0, 0xc3
	.size sparse_insert, .-sparse_insert
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
