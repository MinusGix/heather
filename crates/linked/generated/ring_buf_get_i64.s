# Heather `owned fn` poly_containers_native::ring_buf_get_i64, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program's bytes are certified by ring_buf_get_i64_certificate.hthr; the System V shim around them is outside the proof.
# signature: ring_buf_get_i64(rb_head: u64, rb_len: u64, rb_cap: u64, rb_buf: &[u64], idx: u64, fallback: u64) -> u64
# C: uint64_t ring_buf_get_i64(uint64_t rb_head, uint64_t rb_len, uint64_t rb_cap, const uint64_t *rb_buf, uint64_t rb_buf_len, uint64_t idx, uint64_t fallback);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 352 bytes below the return address (the shim's 64 and the entry's room 288); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`poly_containers_native_ring_buf_get_i64_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# abi: (u64, u64, u64, &[i64], u64, i64) -> i64
	.intel_syntax noprefix
	.text
	.globl ring_buf_get_i64
	.type ring_buf_get_i64, @function
	.p2align 4
ring_buf_get_i64:
	push rbp
	push rbx
	push r12
	push r13
	push r14
	push r15
	push qword ptr [rsp + 56]
	movabs rax, 1048576
	mov rbp, rsp
	sub rbp, rax
	call .Lring_buf_get_i64_entry
	add rsp, 8
	pop r15
	pop r14
	pop r13
	pop r12
	pop rbx
	pop rbp
	ret
	.p2align 4
.Lring_buf_get_i64_program:
.Lring_buf_get_i64_entry:
	.byte 0x4c, 0x8b, 0x54, 0x24, 0x08, 0x48, 0x83, 0xfa, 0x00, 0x75, 0x05, 0x4c, 0x89, 0xd0, 0xeb, 0x43
	.byte 0x49, 0x89, 0xd3, 0x49, 0x83, 0xc3, 0xff, 0x48, 0x89, 0xd0, 0x4c, 0x21, 0xd8, 0x48, 0x83, 0xf8
	.byte 0x00, 0x75, 0x2d, 0x49, 0x39, 0xd0, 0x73, 0x05, 0x4c, 0x89, 0xd0, 0xeb, 0x21, 0x49, 0x39, 0xf1
	.byte 0x73, 0x19, 0x4c, 0x01, 0xcf, 0x4c, 0x21, 0xdf, 0x4c, 0x39, 0xc7, 0x73, 0x09, 0x48, 0x8b, 0x0c
	.byte 0xf9, 0x48, 0x89, 0xc8, 0xeb, 0x03, 0x4c, 0x89, 0xd0, 0xeb, 0x03, 0x4c, 0x89, 0xd0, 0xeb, 0x03
	.byte 0x4c, 0x89, 0xd0, 0xc3
	.size ring_buf_get_i64, .-ring_buf_get_i64
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
