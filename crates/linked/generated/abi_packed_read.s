# Heather `owned fn` linked_abi_demo::abi_packed_read, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program's bytes are certified by abi_packed_read_certificate.hthr; the System V shim around them is outside the proof.
# signature: abi_packed_read(hdr: &{u8, u64}) -> u64
# C: uint64_t abi_packed_read(const void *hdr);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 104 bytes below the return address (the shim's 56 and the entry's room 48); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`linked_abi_demo_abi_packed_read_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
	.intel_syntax noprefix
	.text
	.globl abi_packed_read
	.type abi_packed_read, @function
	.p2align 4
abi_packed_read:
	push rbp
	push rbx
	push r12
	push r13
	push r14
	push r15
	movabs rax, 1048576
	mov rbp, rsp
	sub rbp, rax
	call .Labi_packed_read_entry
	pop r15
	pop r14
	pop r13
	pop r12
	pop rbx
	pop rbp
	ret
	.p2align 4
.Labi_packed_read_program:
.Labi_packed_read_entry:
	.byte 0x48, 0x89, 0xf9, 0x48, 0x0f, 0xb6, 0x09, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x8b, 0x17, 0x48, 0x01
	.byte 0xd1, 0x48, 0x89, 0xc8, 0xc3
	.size abi_packed_read, .-abi_packed_read
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
