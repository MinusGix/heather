# Heather `owned fn` poly_containers_native::ring_buf_push_i64, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program's bytes are certified by ring_buf_push_i64_certificate.hthr; the System V shim around them is outside the proof.
# signature: ring_buf_push_i64(rb_head: &mut u64, rb_len: &mut u64, rb_cap: &mut u64, rb_buf: &mut [u64], val: u64) -> u64
# C: struct ring_buf_push_i64_answer { uint64_t w0, w1, w2, w3; } ring_buf_push_i64(uint64_t rb_head, uint64_t rb_len, uint64_t rb_cap, uint64_t *rb_buf, uint64_t rb_buf_len, uint64_t val);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 832 bytes below the return address (the shim's 64 and the entry's room 768); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`poly_containers_native_ring_buf_push_i64_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# abi: (&mut u64, &mut u64, &mut u64, &mut [i64], i64) -> u64
	.intel_syntax noprefix
	.text
	.globl ring_buf_push_i64
	.type ring_buf_push_i64, @function
	.p2align 4
ring_buf_push_i64:
	push rbp
	push rbx
	push r12
	push r13
	push r14
	push r15
	push rdi
	mov rdi, rsi
	mov rsi, rdx
	mov rdx, rcx
	mov rcx, r8
	mov r8, r9
	mov r9, qword ptr [rsp + 64]
	movabs rax, 1048576
	mov rbp, rsp
	sub rbp, rax
	call .Lring_buf_push_i64_entry
	mov rbx, qword ptr [rsp + 0]
	mov qword ptr [rbx + 0], rax
	mov qword ptr [rbx + 8], rdx
	mov qword ptr [rbx + 16], rcx
	mov qword ptr [rbx + 24], rsi
	mov rax, rbx
	add rsp, 8
	pop r15
	pop r14
	pop r13
	pop r12
	pop rbx
	pop rbp
	ret
	.p2align 4
.Lring_buf_push_i64_program:
.Lring_buf_push_i64_entry:
	.byte 0x48, 0x83, 0xfa, 0x00, 0x75, 0x0e, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x00, 0x00
	.byte 0x00, 0x00, 0xeb, 0x63, 0x49, 0x89, 0xd2, 0x49, 0x83, 0xc2, 0xff, 0x49, 0x89, 0xd3, 0x4d, 0x21
	.byte 0xd3, 0x49, 0x83, 0xfb, 0x00, 0x75, 0x44, 0x49, 0x39, 0xd0, 0x73, 0x08, 0x41, 0xba, 0x00, 0x00
	.byte 0x00, 0x00, 0xeb, 0x35, 0x48, 0x39, 0xd6, 0x73, 0x27, 0x4c, 0x8d, 0x1c, 0x37, 0x4d, 0x21, 0xd3
	.byte 0x4d, 0x39, 0xc3, 0x73, 0x13, 0x48, 0x83, 0xc6, 0x01, 0x4e, 0x8d, 0x1c, 0xd9, 0x4d, 0x89, 0x0b
	.byte 0x41, 0xbb, 0x01, 0x00, 0x00, 0x00, 0xeb, 0x06, 0x41, 0xbb, 0x00, 0x00, 0x00, 0x00, 0xeb, 0x06
	.byte 0x41, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xda, 0xeb, 0x06, 0x41, 0xba, 0x00, 0x00, 0x00
	.byte 0x00, 0x4d, 0x89, 0xd0, 0x49, 0x89, 0xd1, 0x4c, 0x89, 0xc0, 0x48, 0x89, 0xfa, 0x48, 0x89, 0xf1
	.byte 0x4c, 0x89, 0xce, 0xc3
	.size ring_buf_push_i64, .-ring_buf_push_i64
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
