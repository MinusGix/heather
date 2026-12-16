# Heather `owned fn` lexer_name::lex_name, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program and direct System V entry bytes are certified by lex_name_certificate.hthr.
# signature: lex_name(text: &[u8]) -> (u64, u64)
# C: struct lex_name_answer { uint64_t first, second; } lex_name(const uint8_t *text, uint64_t text_len);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 0 bytes below the return address (the shim's 0 and the entry's room 0); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`lexer_name_lex_name_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# source: public System V entry (`lexer_name_lex_name_source_sysv_entry`) at the declared input and output encoders
	.intel_syntax noprefix
	.text
	.globl lex_name
	.type lex_name, @function
	.p2align 4
lex_name:
.Llex_name_program:
.Llex_name_entry:
	.byte 0x48, 0x31, 0xc9, 0x48, 0x39, 0xf1, 0x73, 0x07, 0x48, 0x0f, 0xb6, 0x0c, 0x0f, 0xeb, 0x03, 0x48
	.byte 0x31, 0xc9, 0x48, 0x83, 0xf9, 0x3f, 0x75, 0x1f, 0x48, 0x83, 0xfe, 0x01, 0x75, 0x0e, 0x40, 0xb8
	.byte 0x01, 0x00, 0x00, 0x00, 0x40, 0xba, 0x01, 0x00, 0x00, 0x00, 0xeb, 0x09, 0x40, 0xb8, 0x01, 0x00
	.byte 0x00, 0x00, 0x48, 0x31, 0xd2, 0xeb, 0x06, 0x48, 0x31, 0xc0, 0x48, 0x31, 0xd2, 0xc3
	.size lex_name, .-lex_name
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
