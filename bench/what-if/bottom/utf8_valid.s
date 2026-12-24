# An arm that goes on with the loop makes the test for the next round itself, and doesn't jump to it
.intel_syntax noprefix
.globl utf8_valid
.type utf8_valid, @function
.text
.p2align 6
.L0:
sub    rsp,0x8
.L4:
mov    eax,0x0
.L9:
mov    ecx,0x1
.Le:
mov    QWORD PTR [rsp],r15
.L12:
cmp    rax,rdx
.L15:
jae .L2e7
.L1b:
movzx  esi,BYTE PTR [rdi+rax*1]
.L1f:
cmp    sil,0x80
.L23:
jae .L32
.L29:
add    rax,0x1
.L2d:
cmp rax,rdx
jb .L1b
jmp .L2e7
.L32:
cmp    sil,0xc2
.L36:
jae .L49
.L3c:
mov    ecx,0x0
.L41:
mov    rax,rdx
.L44:
jmp .L2de
.L49:
lea    r8,[rax+0x1]
.L4d:
cmp    r8,rdx
.L50:
jae .L60
.L56:
movzx  r8d,BYTE PTR [rdi+r8*1]
.L5b:
jmp .L66
.L60:
mov    r8d,0x0
.L66:
cmp    sil,0xe0
.L6a:
jae .Lb9
.L70:
and    r8d,0xc0
.L77:
cmp    r8b,0x80
.L7b:
jne .Lac
.L81:
mov    rsi,rdx
.L84:
sub    rsi,rax
.L87:
mov    r8d,0x2
.L8d:
cmp    r8,rsi
.L90:
ja .L9f
.L96:
add    rax,0x2
.L9a:
jmp .L2de
.L9f:
mov    ecx,0x0
.La4:
mov    rax,rdx
.La7:
jmp .L2de
.Lac:
mov    ecx,0x0
.Lb1:
mov    rax,rdx
.Lb4:
jmp .L2de
.Lb9:
lea    r9,[rax+0x2]
.Lbd:
cmp    r9,rdx
.Lc0:
jae .Ld0
.Lc6:
movzx  r9d,BYTE PTR [rdi+r9*1]
.Lcb:
jmp .Ld6
.Ld0:
mov    r9d,0x0
.Ld6:
cmp    sil,0xf0
.Lda:
jae .L1b9
.Le0:
mov    r10,r8
.Le3:
and    r10d,0xc0
.Lea:
cmp    r10b,0x80
.Lee:
jne .L1ac
.Lf4:
and    r9d,0xc0
.Lfb:
cmp    r9b,r10b
.Lfe:
jne .L19f
.L104:
mov    r9d,0x0
.L10a:
cmp    sil,0xe0
.L10e:
setne  r9b
.L112:
mov    r10d,0x9f
.L118:
mov    r11d,0x0
.L11e:
cmp    r10b,r8b
.L121:
setb   r11b
.L125:
or     r9d,r11d
.L128:
cmp    r9b,0x0
.L12c:
je .L192
.L132:
mov    r9d,0x0
.L138:
cmp    sil,0xed
.L13c:
setne  r9b
.L140:
mov    esi,0x0
.L145:
cmp    r8b,0xa0
.L149:
setb   sil
.L14d:
or     r9d,esi
.L150:
cmp    r9b,0x0
.L154:
je .L185
.L15a:
mov    rsi,rdx
.L15d:
sub    rsi,rax
.L160:
mov    r8d,0x3
.L166:
cmp    r8,rsi
.L169:
ja .L178
.L16f:
add    rax,0x3
.L173:
jmp .L2de
.L178:
mov    ecx,0x0
.L17d:
mov    rax,rdx
.L180:
jmp .L2de
.L185:
mov    ecx,0x0
.L18a:
mov    rax,rdx
.L18d:
jmp .L2de
.L192:
mov    ecx,0x0
.L197:
mov    rax,rdx
.L19a:
jmp .L2de
.L19f:
mov    ecx,0x0
.L1a4:
mov    rax,rdx
.L1a7:
jmp .L2de
.L1ac:
mov    ecx,0x0
.L1b1:
mov    rax,rdx
.L1b4:
jmp .L2de
.L1b9:
cmp    sil,0xf5
.L1bd:
jae .L2d6
.L1c3:
lea    r10,[rax+0x3]
.L1c7:
cmp    r10,rdx
.L1ca:
jae .L1da
.L1d0:
movzx  r10d,BYTE PTR [rdi+r10*1]
.L1d5:
jmp .L1e0
.L1da:
mov    r10d,0x0
.L1e0:
mov    r11,r8
.L1e3:
and    r11d,0xc0
.L1ea:
cmp    r11b,0x80
.L1ee:
jne .L2c9
.L1f4:
and    r9d,0xc0
.L1fb:
cmp    r9b,r11b
.L1fe:
jne .L2bc
.L204:
and    r10d,0xc0
.L20b:
cmp    r10b,r11b
.L20e:
jne .L2af
.L214:
mov    r9d,0x0
.L21a:
cmp    sil,0xf0
.L21e:
setne  r9b
.L222:
mov    r10d,0x8f
.L228:
mov    r11d,0x0
.L22e:
cmp    r10b,r8b
.L231:
setb   r11b
.L235:
or     r9d,r11d
.L238:
cmp    r9b,0x0
.L23c:
je .L2a2
.L242:
mov    r9d,0x0
.L248:
cmp    sil,0xf4
.L24c:
setne  r9b
.L250:
mov    esi,0x0
.L255:
cmp    r8b,0x90
.L259:
setb   sil
.L25d:
or     r9d,esi
.L260:
cmp    r9b,0x0
.L264:
je .L295
.L26a:
mov    rsi,rdx
.L26d:
sub    rsi,rax
.L270:
mov    r8d,0x4
.L276:
cmp    r8,rsi
.L279:
ja .L288
.L27f:
add    rax,0x4
.L283:
jmp .L2de
.L288:
mov    ecx,0x0
.L28d:
mov    rax,rdx
.L290:
jmp .L2de
.L295:
mov    ecx,0x0
.L29a:
mov    rax,rdx
.L29d:
jmp .L2de
.L2a2:
mov    ecx,0x0
.L2a7:
mov    rax,rdx
.L2aa:
jmp .L2de
.L2af:
mov    ecx,0x0
.L2b4:
mov    rax,rdx
.L2b7:
jmp .L2de
.L2bc:
mov    ecx,0x0
.L2c1:
mov    rax,rdx
.L2c4:
jmp .L2de
.L2c9:
mov    ecx,0x0
.L2ce:
mov    rax,rdx
.L2d1:
jmp .L2de
.L2d6:
mov    ecx,0x0
.L2db:
mov    rax,rdx
.L2de:
cmp    rax,rdx
.L2e1:
jb .L1b
.L2e7:
mov    r15,QWORD PTR [rsp]
.L2eb:
mov    rax,rcx
.L2ee:
add    rsp,0x8
.L2f2:
ret
.L2f3:
mov    eax,0x0
.L2f8:
cmp    rdx,rsi
.L2fb:
setbe  al
.L2fe:
ret
utf8_valid:
.L2ff:
call .L2f3
.L304:
cmp    eax,0x0
.L307:
jne .L0
.L30d:
ud2
.size utf8_valid, .-utf8_valid
