# Heather `owned fn` owned_union_find_tests::uf_find, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program and direct System V entry bytes are certified by uf_find_certificate.hthr.
# signature: uf_find(parent: &mut [u64], n: u64, start: u64) -> u64
# C: uint64_t uf_find(uint64_t *parent, uint64_t parent_len, uint64_t n, uint64_t start);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 352 bytes below the return address (the shim's 0 and the entry's room 352); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`owned_union_find_tests_uf_find_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# source: public System V entry (`owned_union_find_tests_uf_find_source_sysv_entry`) at the declared input and output encoders
	.intel_syntax noprefix
	.text
	.globl uf_find
	.type uf_find, @function
	.p2align 4
uf_find:
.Luf_find_program:
.Luf_find_entry:
	.byte 0x4d, 0x31, 0xc0, 0x49, 0x39, 0xd0, 0x73, 0x38, 0x48, 0x39, 0xf1, 0x73, 0x06, 0x4c, 0x8b, 0x04
	.byte 0xcf, 0xeb, 0x03, 0x4d, 0x31, 0xc0, 0x49, 0x39, 0xc8, 0x74, 0x25, 0x49, 0x39, 0xf0, 0x73, 0x06
	.byte 0x4e, 0x8b, 0x04, 0xc7, 0xeb, 0x03, 0x4d, 0x31, 0xc0, 0x48, 0x39, 0xf1, 0x73, 0x09, 0x4c, 0x8d
	.byte 0x0c, 0xcf, 0x4d, 0x89, 0x01, 0xeb, 0x00, 0x48, 0x83, 0xc2, 0xff, 0x4c, 0x89, 0xc1, 0xeb, 0xc0
	.byte 0x48, 0x89, 0xce, 0x48, 0x89, 0xf0, 0xc3, 0x48, 0x31, 0xc0, 0xc3
	.size uf_find, .-uf_find
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
