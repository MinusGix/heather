	.text
	.p2align 4
	.globl	k_strlen
	.type	k_strlen, @function
k_strlen:
	endbr64
	cmpb	$0, (%rdi)
	je	.L4
	movq	%rdi, %rax
	.p2align 4,,10
	.p2align 3
.L3:
	addq	$1, %rax
	cmpb	$0, (%rax)
	jne	.L3
	subq	%rdi, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L4:
	xorl	%eax, %eax
	ret
	.size	k_strlen, .-k_strlen
	.p2align 4
	.globl	k_strnlen
	.type	k_strnlen, @function
k_strnlen:
	endbr64
	leaq	(%rdi,%rsi), %rdx
	movq	%rdi, %rax
	testq	%rsi, %rsi
	jne	.L10
	jmp	.L14
	.p2align 4,,10
	.p2align 3
.L11:
	addq	$1, %rax
	cmpq	%rax, %rdx
	je	.L15
.L10:
	cmpb	$0, (%rax)
	jne	.L11
	subq	%rdi, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L15:
	movq	%rdx, %rax
	subq	%rdi, %rax
	ret
.L14:
	xorl	%eax, %eax
	ret
	.size	k_strnlen, .-k_strnlen
	.p2align 4
	.globl	k_strcmp
	.type	k_strcmp, @function
k_strcmp:
	endbr64
	xorl	%eax, %eax
	jmp	.L20
	.p2align 4,,10
	.p2align 3
.L17:
	addq	$1, %rax
	testb	%dl, %dl
	je	.L22
.L20:
	movzbl	(%rdi,%rax), %edx
	cmpb	(%rsi,%rax), %dl
	je	.L17
	sbbl	%eax, %eax
	orl	$1, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L22:
	xorl	%eax, %eax
	ret
	.size	k_strcmp, .-k_strcmp
	.p2align 4
	.globl	k_strncmp
	.type	k_strncmp, @function
k_strncmp:
	endbr64
	testq	%rdx, %rdx
	je	.L29
	xorl	%eax, %eax
	jmp	.L26
	.p2align 4,,10
	.p2align 3
.L25:
	testb	%cl, %cl
	je	.L29
	addq	$1, %rax
	cmpq	%rdx, %rax
	je	.L29
.L26:
	movzbl	(%rdi,%rax), %ecx
	cmpb	(%rsi,%rax), %cl
	je	.L25
	sbbl	%eax, %eax
	orl	$1, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L29:
	xorl	%eax, %eax
	ret
	.size	k_strncmp, .-k_strncmp
	.p2align 4
	.globl	k_strchr
	.type	k_strchr, @function
k_strchr:
	endbr64
	movzbl	(%rdi), %eax
	movl	%esi, %edx
	cmpb	%sil, %al
	jne	.L33
	jmp	.L34
	.p2align 4,,10
	.p2align 3
.L37:
	movzbl	1(%rdi), %eax
	addq	$1, %rdi
	cmpb	%dl, %al
	je	.L34
.L33:
	testb	%al, %al
	jne	.L37
	xorl	%eax, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L34:
	movq	%rdi, %rax
	ret
	.size	k_strchr, .-k_strchr
	.p2align 4
	.globl	k_strrchr
	.type	k_strrchr, @function
k_strrchr:
	endbr64
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L40:
	movzbl	(%rdi), %eax
	cmpb	%al, %sil
	cmove	%rdi, %rdx
	addq	$1, %rdi
	testb	%al, %al
	jne	.L40
	movq	%rdx, %rax
	ret
	.size	k_strrchr, .-k_strrchr
	.p2align 4
	.globl	k_strcpy
	.type	k_strcpy, @function
k_strcpy:
	endbr64
	movq	%rdi, %rax
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L43:
	movzbl	(%rsi,%rdx), %ecx
	movb	%cl, (%rax,%rdx)
	addq	$1, %rdx
	testb	%cl, %cl
	jne	.L43
	ret
	.size	k_strcpy, .-k_strcpy
	.p2align 4
	.globl	k_strspn
	.type	k_strspn, @function
k_strspn:
	endbr64
	movzbl	(%rdi), %r8d
	testb	%r8b, %r8b
	je	.L52
	movzbl	(%rsi), %r9d
	movq	%rdi, %rax
	testb	%r9b, %r9b
	je	.L56
	.p2align 4,,10
	.p2align 3
.L51:
	movq	%rsi, %rcx
	movl	%r9d, %edx
	jmp	.L49
	.p2align 4,,10
	.p2align 3
.L57:
	movzbl	1(%rcx), %edx
	addq	$1, %rcx
	testb	%dl, %dl
	je	.L56
.L49:
	cmpb	%dl, %r8b
	jne	.L57
	movzbl	1(%rax), %r8d
	addq	$1, %rax
	testb	%r8b, %r8b
	jne	.L51
.L56:
	subq	%rdi, %rax
	ret
.L52:
	xorl	%eax, %eax
	ret
	.size	k_strspn, .-k_strspn
	.p2align 4
	.globl	k_memset
	.type	k_memset, @function
k_memset:
	endbr64
	testq	%rdx, %rdx
	je	.L63
	subq	$8, %rsp
	movsbl	%sil, %esi
	call	memset@PLT
	addq	$8, %rsp
	ret
	.p2align 4,,10
	.p2align 3
.L63:
	movq	%rdi, %rax
	ret
	.size	k_memset, .-k_memset
	.p2align 4
	.globl	k_memcpy
	.type	k_memcpy, @function
k_memcpy:
	endbr64
	movq	%rdi, %rax
	testq	%rdx, %rdx
	je	.L67
	xorl	%ecx, %ecx
	.p2align 4,,10
	.p2align 3
.L68:
	movzbl	(%rsi,%rcx), %r8d
	movb	%r8b, (%rax,%rcx)
	addq	$1, %rcx
	cmpq	%rdx, %rcx
	jne	.L68
.L67:
	ret
	.size	k_memcpy, .-k_memcpy
	.p2align 4
	.globl	k_memmove
	.type	k_memmove, @function
k_memmove:
	endbr64
	movq	%rdi, %rax
	cmpq	%rdi, %rsi
	jb	.L74
	xorl	%ecx, %ecx
	testq	%rdx, %rdx
	je	.L80
	.p2align 4,,10
	.p2align 3
.L75:
	movzbl	(%rsi,%rcx), %edi
	movb	%dil, (%rax,%rcx)
	addq	$1, %rcx
	cmpq	%rdx, %rcx
	jne	.L75
	ret
	.p2align 4,,10
	.p2align 3
.L74:
	testq	%rdx, %rdx
	je	.L80
	subq	$1, %rdx
	.p2align 4,,10
	.p2align 3
.L77:
	movzbl	(%rsi,%rdx), %ecx
	movb	%cl, (%rax,%rdx)
	subq	$1, %rdx
	jnb	.L77
.L80:
	ret
	.size	k_memmove, .-k_memmove
	.p2align 4
	.globl	k_memcmp
	.type	k_memcmp, @function
k_memcmp:
	endbr64
	testq	%rdx, %rdx
	je	.L89
	xorl	%ecx, %ecx
	jmp	.L88
	.p2align 4,,10
	.p2align 3
.L92:
	addq	$1, %rcx
	cmpq	%rcx, %rdx
	je	.L91
.L88:
	movzbl	(%rdi,%rcx), %eax
	movzbl	(%rsi,%rcx), %r8d
	subl	%r8d, %eax
	je	.L92
	ret
	.p2align 4,,10
	.p2align 3
.L91:
	ret
.L89:
	xorl	%eax, %eax
	ret
	.size	k_memcmp, .-k_memcmp
	.p2align 4
	.globl	k_memchr
	.type	k_memchr, @function
k_memchr:
	endbr64
	addq	%rdi, %rdx
	jmp	.L94
	.p2align 4,,10
	.p2align 3
.L96:
	leaq	1(%rdi), %rax
	cmpb	%sil, (%rdi)
	je	.L97
	movq	%rax, %rdi
.L94:
	cmpq	%rdx, %rdi
	jne	.L96
	xorl	%eax, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L97:
	movq	%rdi, %rax
	ret
	.size	k_memchr, .-k_memchr
	.p2align 4
	.globl	k_memscan
	.type	k_memscan, @function
k_memscan:
	endbr64
	movq	%rdi, %rax
	testq	%rdx, %rdx
	je	.L98
	addq	%rdi, %rdx
	jmp	.L100
	.p2align 4,,10
	.p2align 3
.L103:
	addq	$1, %rax
	cmpq	%rax, %rdx
	je	.L98
.L100:
	cmpb	%sil, (%rax)
	jne	.L103
.L98:
	ret
	.size	k_memscan, .-k_memscan
	.p2align 4
	.globl	k_memweight
	.type	k_memweight, @function
k_memweight:
	endbr64
	testq	%rsi, %rsi
	je	.L109
	leaq	(%rdi,%rsi,8), %rsi
	xorl	%ecx, %ecx
	.p2align 4,,10
	.p2align 3
.L108:
	movq	(%rdi), %rax
	testq	%rax, %rax
	je	.L106
	.p2align 4,,10
	.p2align 3
.L107:
	leaq	-1(%rax), %rdx
	addq	$1, %rcx
	andq	%rdx, %rax
	jne	.L107
.L106:
	addq	$8, %rdi
	cmpq	%rsi, %rdi
	jne	.L108
	movq	%rcx, %rax
	ret
.L109:
	xorl	%ecx, %ecx
	movq	%rcx, %rax
	ret
	.size	k_memweight, .-k_memweight
	.p2align 4
	.globl	k_adler32
	.type	k_adler32, @function
k_adler32:
	endbr64
	movl	%edi, %eax
	movzwl	%di, %ecx
	shrl	$16, %eax
	testq	%rdx, %rdx
	je	.L116
	addq	%rsi, %rdx
	movl	$2147975281, %r8d
	.p2align 4,,10
	.p2align 3
.L117:
	movzbl	(%rsi), %edi
	addq	$1, %rsi
	addl	%edi, %ecx
	movq	%rcx, %rdi
	imulq	%r8, %rcx
	shrq	$47, %rcx
	imull	$65521, %ecx, %r9d
	subl	%r9d, %edi
	addl	%edi, %eax
	movl	%edi, %ecx
	movl	%eax, %eax
	movq	%rax, %rdi
	imulq	%r8, %rax
	shrq	$47, %rax
	imull	$65521, %eax, %r9d
	movl	%edi, %eax
	subl	%r9d, %eax
	cmpq	%rsi, %rdx
	jne	.L117
.L116:
	sall	$16, %eax
	orl	%ecx, %eax
	ret
	.size	k_adler32, .-k_adler32
	.p2align 4
	.globl	k_crc32_le_bits
	.type	k_crc32_le_bits, @function
k_crc32_le_bits:
	endbr64
	movl	%edi, %eax
	testq	%rdx, %rdx
	je	.L122
	leaq	(%rsi,%rdx), %rdi
	.p2align 4,,10
	.p2align 3
.L125:
	movzbl	(%rsi), %edx
	addq	$1, %rsi
	movl	$8, %ecx
	xorl	%edx, %eax
	.p2align 4,,10
	.p2align 3
.L124:
	movl	%eax, %edx
	shrl	%eax
	andl	$1, %edx
	negl	%edx
	andl	$-306674912, %edx
	xorl	%edx, %eax
	subl	$1, %ecx
	jne	.L124
	cmpq	%rsi, %rdi
	jne	.L125
.L122:
	ret
	.size	k_crc32_le_bits, .-k_crc32_le_bits
	.p2align 4
	.globl	k_crc16_bits
	.type	k_crc16_bits, @function
k_crc16_bits:
	endbr64
	movl	%edi, %eax
	testq	%rdx, %rdx
	je	.L129
	leaq	(%rsi,%rdx), %rdi
	.p2align 4,,10
	.p2align 3
.L132:
	movzbl	(%rsi), %edx
	addq	$1, %rsi
	movl	$8, %ecx
	xorl	%edx, %eax
	.p2align 4,,10
	.p2align 3
.L131:
	movl	%eax, %edx
	shrw	%ax
	andl	$1, %edx
	negl	%edx
	andw	$-24575, %dx
	xorl	%edx, %eax
	subl	$1, %ecx
	jne	.L131
	cmpq	%rsi, %rdi
	jne	.L132
.L129:
	ret
	.size	k_crc16_bits, .-k_crc16_bits
	.p2align 4
	.globl	k_fletcher32
	.type	k_fletcher32, @function
k_fletcher32:
	endbr64
	testq	%rsi, %rsi
	je	.L139
	leaq	(%rdi,%rsi,2), %rsi
	movl	$65535, %eax
	movl	$65535, %ecx
	.p2align 4,,10
	.p2align 3
.L138:
	movzwl	(%rdi), %edx
	addq	$2, %rdi
	addl	%ecx, %edx
	addl	%edx, %eax
	movzwl	%dx, %ecx
	shrl	$16, %edx
	addl	%edx, %ecx
	movzwl	%ax, %edx
	shrl	$16, %eax
	addl	%edx, %eax
	cmpq	%rdi, %rsi
	jne	.L138
	sall	$16, %eax
	orl	%ecx, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L139:
	movl	$-1, %eax
	ret
	.size	k_fletcher32, .-k_fletcher32
	.p2align 4
	.globl	k_csum16
	.type	k_csum16, @function
k_csum16:
	endbr64
	testq	%rsi, %rsi
	je	.L146
	leaq	(%rdi,%rsi,2), %rcx
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L143:
	movzwl	(%rdi), %edx
	addq	$2, %rdi
	addq	%rdx, %rax
	cmpq	%rdi, %rcx
	jne	.L143
	movq	%rax, %rdx
	shrq	$16, %rdx
	je	.L150
	.p2align 4,,10
	.p2align 3
.L145:
	movzwl	%ax, %eax
	addq	%rdx, %rax
	movq	%rax, %rdx
	shrq	$16, %rdx
	jne	.L145
.L150:
	notl	%eax
	ret
	.p2align 4,,10
	.p2align 3
.L146:
	movl	$-1, %eax
	ret
	.size	k_csum16, .-k_csum16
	.p2align 4
	.globl	k_csum_add32
	.type	k_csum_add32, @function
k_csum_add32:
	endbr64
	testq	%rsi, %rsi
	je	.L156
	leaq	(%rdi,%rsi,4), %rdx
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L155:
	addl	(%rdi), %eax
	adcl	$0, %eax
	addq	$4, %rdi
	cmpq	%rdx, %rdi
	jne	.L155
	ret
	.p2align 4,,10
	.p2align 3
.L156:
	xorl	%eax, %eax
	ret
	.size	k_csum_add32, .-k_csum_add32
	.p2align 4
	.globl	k_sum_words
	.type	k_sum_words, @function
k_sum_words:
	endbr64
	testq	%rsi, %rsi
	je	.L161
	leaq	(%rdi,%rsi,8), %rdx
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L160:
	addq	(%rdi), %rax
	addq	$8, %rdi
	cmpq	%rdx, %rdi
	jne	.L160
	ret
	.p2align 4,,10
	.p2align 3
.L161:
	xorl	%eax, %eax
	ret
	.size	k_sum_words, .-k_sum_words
	.p2align 4
	.globl	k_jhash_mix
	.type	k_jhash_mix, @function
k_jhash_mix:
	endbr64
	movl	%edx, %eax
	subl	%edx, %edi
	addl	%esi, %edx
	roll	$4, %eax
	xorl	%edi, %eax
	subl	%eax, %esi
	roll	$6, %eax
	xorl	%esi, %eax
	subl	%eax, %edx
	roll	$8, %eax
	xorl	%edx, %eax
	ret
	.size	k_jhash_mix, .-k_jhash_mix
	.p2align 4
	.globl	k_fnv1a
	.type	k_fnv1a, @function
k_fnv1a:
	endbr64
	testq	%rsi, %rsi
	je	.L167
	addq	%rdi, %rsi
	movl	$-2128831035, %eax
	.p2align 4,,10
	.p2align 3
.L166:
	movzbl	(%rdi), %edx
	addq	$1, %rdi
	xorl	%edx, %eax
	imull	$16777619, %eax, %eax
	cmpq	%rdi, %rsi
	jne	.L166
	ret
	.p2align 4,,10
	.p2align 3
.L167:
	movl	$-2128831035, %eax
	ret
	.size	k_fnv1a, .-k_fnv1a
	.p2align 4
	.globl	k_hweight64
	.type	k_hweight64, @function
k_hweight64:
	endbr64
	movabsq	$6148914691236517205, %rdx
	movq	%rdi, %rax
	shrq	%rax
	andq	%rdx, %rax
	subq	%rax, %rdi
	movabsq	$3689348814741910323, %rax
	movq	%rdi, %rdx
	shrq	$2, %rdi
	andq	%rax, %rdx
	andq	%rax, %rdi
	addq	%rdi, %rdx
	movq	%rdx, %rax
	shrq	$4, %rax
	addq	%rdx, %rax
	movabsq	$1085102592571150095, %rdx
	andq	%rdx, %rax
	movabsq	$72340172838076673, %rdx
	imulq	%rdx, %rax
	shrq	$56, %rax
	ret
	.size	k_hweight64, .-k_hweight64
	.p2align 4
	.globl	k_gcd
	.type	k_gcd, @function
k_gcd:
	endbr64
	movq	%rdi, %rax
	movq	%rsi, %rdx
	testq	%rsi, %rsi
	je	.L173
	.p2align 4,,10
	.p2align 3
.L172:
	movq	%rdx, %rcx
	xorl	%edx, %edx
	divq	%rcx
	movq	%rcx, %rax
	testq	%rdx, %rdx
	jne	.L172
	movq	%rcx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L173:
	movq	%rdi, %rcx
	movq	%rcx, %rax
	ret
	.size	k_gcd, .-k_gcd
	.p2align 4
	.globl	k_int_sqrt
	.type	k_int_sqrt, @function
k_int_sqrt:
	endbr64
	movq	%rdi, %rax
	cmpq	$1, %rdi
	jbe	.L175
	movl	$32, %ecx
	xorl	%eax, %eax
	movabsq	$4611686018427387904, %rdx
	.p2align 4,,10
	.p2align 3
.L178:
	leaq	(%rdx,%rax), %rsi
	shrq	%rax
	cmpq	%rsi, %rdi
	jb	.L177
	subq	%rsi, %rdi
	addq	%rdx, %rax
.L177:
	shrq	$2, %rdx
	subl	$1, %ecx
	jne	.L178
.L175:
	ret
	.size	k_int_sqrt, .-k_int_sqrt
	.p2align 4
	.globl	k_rol32
	.type	k_rol32, @function
k_rol32:
	endbr64
	movl	%edi, %eax
	movl	%esi, %ecx
	roll	%cl, %eax
	ret
	.size	k_rol32, .-k_rol32
	.p2align 4
	.globl	k_swab16
	.type	k_swab16, @function
k_swab16:
	endbr64
	movl	%edi, %eax
	rolw	$8, %ax
	ret
	.size	k_swab16, .-k_swab16
	.p2align 4
	.globl	k_get_le32
	.type	k_get_le32, @function
k_get_le32:
	endbr64
	movl	(%rdi), %eax
	ret
	.size	k_get_le32, .-k_get_le32
	.p2align 4
	.globl	k_put_le16
	.type	k_put_le16, @function
k_put_le16:
	endbr64
	movw	%si, (%rdi)
	ret
	.size	k_put_le16, .-k_put_le16
	.p2align 4
	.globl	k_hex_to_bin
	.type	k_hex_to_bin, @function
k_hex_to_bin:
	endbr64
	leal	-48(%rdi), %eax
	cmpb	$9, %al
	jbe	.L189
	orl	$32, %edi
	leal	-97(%rdi), %edx
	movzbl	%dil, %edi
	cmpb	$6, %dl
	leal	-87(%rdi), %eax
	movl	$-1, %edx
	cmovnb	%edx, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L189:
	movzbl	%dil, %edi
	leal	-48(%rdi), %eax
	ret
	.size	k_hex_to_bin, .-k_hex_to_bin
	.p2align 4
	.globl	k_parse_u64
	.type	k_parse_u64, @function
k_parse_u64:
	endbr64
	movzbl	(%rdi), %eax
	leal	-48(%rax), %edx
	cmpb	$9, %dl
	movl	$0, %edx
	ja	.L190
	.p2align 4,,10
	.p2align 3
.L192:
	subl	$48, %eax
	leaq	(%rdx,%rdx,4), %rdx
	addq	$1, %rdi
	movsbq	%al, %rax
	leaq	(%rax,%rdx,2), %rdx
	movzbl	(%rdi), %eax
	leal	-48(%rax), %ecx
	cmpb	$9, %cl
	jbe	.L192
.L190:
	movq	%rdx, %rax
	ret
	.size	k_parse_u64, .-k_parse_u64
	.p2align 4
	.globl	k_find_first_bit
	.type	k_find_first_bit, @function
k_find_first_bit:
	endbr64
	movq	%rsi, %rax
	testq	%rsi, %rsi
	je	.L196
	xorl	%edx, %edx
	jmp	.L198
	.p2align 4,,10
	.p2align 3
.L197:
	addq	$64, %rdx
	addq	$8, %rdi
	cmpq	%rax, %rdx
	jnb	.L196
.L198:
	movq	(%rdi), %rcx
	testq	%rcx, %rcx
	je	.L197
	rep bsfq	%rcx, %rcx
	movslq	%ecx, %rcx
	addq	%rcx, %rdx
	cmpq	%rdx, %rax
	cmova	%rdx, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L196:
	ret
	.size	k_find_first_bit, .-k_find_first_bit
	.p2align 4
	.globl	k_bsearch_u64
	.type	k_bsearch_u64, @function
k_bsearch_u64:
	endbr64
	xorl	%ecx, %ecx
	jmp	.L207
	.p2align 4,,10
	.p2align 3
.L208:
	movq	%rsi, %rax
	subq	%rcx, %rax
	shrq	%rax
	addq	%rcx, %rax
	cmpq	%rdx, (%rdi,%rax,8)
	je	.L203
	jb	.L210
	movq	%rax, %rsi
.L207:
	cmpq	%rsi, %rcx
	jb	.L208
	movq	$-1, %rax
.L203:
	ret
	.p2align 4,,10
	.p2align 3
.L210:
	leaq	1(%rax), %rcx
	jmp	.L207
	.size	k_bsearch_u64, .-k_bsearch_u64
	.p2align 4
	.globl	k_max_array
	.type	k_max_array, @function
k_max_array:
	endbr64
	testq	%rsi, %rsi
	je	.L214
	leaq	(%rdi,%rsi,8), %rcx
	xorl	%eax, %eax
	andl	$1, %esi
	je	.L213
	movq	(%rdi), %rdx
	cmpq	%rdx, %rax
	cmovb	%rdx, %rax
	addq	$8, %rdi
	cmpq	%rcx, %rdi
	je	.L221
	.p2align 4,,10
	.p2align 3
.L213:
	movq	(%rdi), %rdx
	cmpq	%rdx, %rax
	cmovb	%rdx, %rax
	movq	8(%rdi), %rdx
	cmpq	%rdx, %rax
	cmovb	%rdx, %rax
	addq	$16, %rdi
	cmpq	%rcx, %rdi
	jne	.L213
	ret
	.p2align 4,,10
	.p2align 3
.L214:
	xorl	%eax, %eax
	ret
.L221:
	ret
	.size	k_max_array, .-k_max_array
	.p2align 4
	.globl	k_count_byte
	.type	k_count_byte, @function
k_count_byte:
	endbr64
	testq	%rsi, %rsi
	je	.L225
	addq	%rdi, %rsi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L224:
	xorl	%ecx, %ecx
	cmpb	%dl, (%rdi)
	sete	%cl
	addq	$1, %rdi
	addq	%rcx, %rax
	cmpq	%rdi, %rsi
	jne	.L224
	ret
	.p2align 4,,10
	.p2align 3
.L225:
	xorl	%eax, %eax
	ret
	.size	k_count_byte, .-k_count_byte
	.p2align 4
	.globl	k_reverse_bytes
	.type	k_reverse_bytes, @function
k_reverse_bytes:
	endbr64
	cmpq	$1, %rsi
	jbe	.L227
	subq	$1, %rsi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L229:
	movzbl	(%rdi,%rax), %edx
	movzbl	(%rdi,%rsi), %ecx
	movb	%cl, (%rdi,%rax)
	addq	$1, %rax
	movb	%dl, (%rdi,%rsi)
	subq	$1, %rsi
	cmpq	%rsi, %rax
	jb	.L229
.L227:
	ret
	.size	k_reverse_bytes, .-k_reverse_bytes
	.p2align 4
	.globl	k_add_u64
	.type	k_add_u64, @function
k_add_u64:
	endbr64
	testq	%rdx, %rdx
	je	.L231
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L233:
	movq	(%rsi,%rax,8), %rcx
	addq	%rcx, (%rdi,%rax,8)
	addq	$1, %rax
	cmpq	%rax, %rdx
	jne	.L233
.L231:
	ret
	.size	k_add_u64, .-k_add_u64
