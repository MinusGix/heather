	.text
	.p2align 4
	.type	helper, @function
helper:
	leaq	1(%rdi,%rdi,2), %rax
	ret
	.size	helper, .-helper
	.p2align 4
	.globl	mix
	.type	mix, @function
mix:
	endbr64
	movq	%rdi, %rax
	andq	%rsi, %rdi
	xorq	%rsi, %rax
	subq	%rdi, %rax
	ret
	.size	mix, .-mix
	.p2align 4
	.globl	max_u64
	.type	max_u64, @function
max_u64:
	endbr64
	cmpq	%rdi, %rsi
	movq	%rdi, %rax
	cmovnb	%rsi, %rax
	ret
	.size	max_u64, .-max_u64
	.p2align 4
	.globl	sum_bytes
	.type	sum_bytes, @function
sum_bytes:
	endbr64
	testq	%rsi, %rsi
	je	.L8
	addq	%rdi, %rsi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L7:
	movzbl	(%rdi), %edx
	addq	$1, %rdi
	addq	%rdx, %rax
	cmpq	%rsi, %rdi
	jne	.L7
	ret
	.p2align 4,,10
	.p2align 3
.L8:
	xorl	%eax, %eax
	ret
	.size	sum_bytes, .-sum_bytes
	.p2align 4
	.globl	first_index
	.type	first_index, @function
first_index:
	endbr64
	movq	%rsi, %rax
	xorl	%ecx, %ecx
	testq	%rsi, %rsi
	jne	.L11
	ret
	.p2align 4,,10
	.p2align 3
.L13:
	addq	$1, %rcx
	cmpq	%rcx, %rax
	je	.L12
.L11:
	cmpb	%dl, (%rdi,%rcx)
	jne	.L13
	movq	%rcx, %rax
.L12:
	ret
	.size	first_index, .-first_index
	.p2align 4
	.globl	scale
	.type	scale, @function
scale:
	endbr64
	mulsd	%xmm1, %xmm0
	ret
	.size	scale, .-scale
	.p2align 4
	.globl	call_strlen
	.type	call_strlen, @function
call_strlen:
	endbr64
	subq	$8, %rsp
	call	strlen@PLT
	addq	$8, %rsp
	addq	$1, %rax
	ret
	.size	call_strlen, .-call_strlen
	.p2align 4
	.globl	uses_helper
	.type	uses_helper, @function
uses_helper:
	endbr64
	call	helper
	addq	$1, %rdi
	movq	%rax, %rdx
	call	helper
	xorq	%rdx, %rax
	ret
	.size	uses_helper, .-uses_helper
	.p2align 4
	.globl	keep_regs
	.type	keep_regs, @function
keep_regs:
	endbr64
	testq	%rsi, %rsi
	je	.L23
	leaq	-8(%rdi,%rsi,8), %rdx
	xorl	%ecx, %ecx
	leaq	(%rdi,%rsi,8), %rsi
	.p2align 4,,10
	.p2align 3
.L22:
	movq	(%rdi), %rax
	imulq	(%rdx), %rax
	addq	$8, %rdi
	subq	$8, %rdx
	addq	%rax, %rcx
	cmpq	%rdi, %rsi
	jne	.L22
	movq	%rcx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L23:
	xorl	%ecx, %ecx
	movq	%rcx, %rax
	ret
	.size	keep_regs, .-keep_regs
	.p2align 4
	.globl	classify
	.type	classify, @function
classify:
	endbr64
	movl	$-1, %eax
	cmpl	$5, %edi
	ja	.L25
	movl	%edi, %edi
	leaq	CSWTCH.10(%rip), %rax
	movl	(%rax,%rdi,4), %eax
.L25:
	ret
	.size	classify, .-classify
	.section	.rodata
	.align 16
	.type	CSWTCH.10, @object
	.size	CSWTCH.10, 24
CSWTCH.10:
	.long	10
	.long	22
	.long	31
	.long	47
	.long	5
	.long	61
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	1f - 0f
	.long	4f - 1f
	.long	5
0:
	.string	"GNU"
1:
	.align 8
	.long	0xc0000002
	.long	3f - 2f
2:
	.long	0x3
3:
	.align 8
4:
