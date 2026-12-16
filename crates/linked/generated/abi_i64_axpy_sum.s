# Heather `owned fn` linked_abi_demo::abi_i64_axpy_sum, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program and direct System V entry bytes are certified by abi_i64_axpy_sum_certificate.hthr.
# signature: abi_i64_axpy_sum(xs: &[u64], scale: u64, bias: u64) -> u64
# C: uint64_t abi_i64_axpy_sum(const uint64_t *xs, uint64_t xs_len, uint64_t scale, uint64_t bias);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 112 bytes below the return address (the shim's 0 and the entry's room 112); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`linked_abi_demo_abi_i64_axpy_sum_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# source: public System V entry (`linked_abi_demo_abi_i64_axpy_sum_source_sysv_entry`) at the declared input and output encoders
# abi: (&[i64], i64, i64) -> i64
	.intel_syntax noprefix
	.text
	.globl abi_i64_axpy_sum
	.type abi_i64_axpy_sum, @function
	.p2align 4
abi_i64_axpy_sum:
.Labi_i64_axpy_sum_program:
.Labi_i64_axpy_sum_entry:
	.byte 0x49, 0x89, 0xf0, 0x4d, 0x31, 0xc9, 0xeb, 0x0f, 0x4e, 0x8b, 0x14, 0xcf, 0x4c, 0x0f, 0xaf, 0xd2
	.byte 0x4c, 0x01, 0xd1, 0x49, 0x83, 0xc1, 0x01, 0x4d, 0x39, 0xc1, 0x72, 0xec, 0x48, 0x89, 0xce, 0x48
	.byte 0x89, 0xf0, 0xc3, 0x48, 0x31, 0xc0, 0xc3
	.size abi_i64_axpy_sum, .-abi_i64_axpy_sum
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
