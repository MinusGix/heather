# The two addresses that meet are computed first, so that neither has an index
.intel_syntax noprefix
.globl heapsort
.type heapsort, @function
.p2align 6
.T0:
sub    rsp,0x8
lea    rax,[rcx-0x2]
mov    QWORD PTR [rsp],r15
movabs r8,0x7fffffffffffffff
cmp    rdx,r8
ja .Tc4
.T1f:
mov    r8d,0x2
cmp    r8,rcx
ja .Tb5
mov    r8,rdx
shl    r8,1
cmp    r8,rax
ja .Ta6
lea    r9,[r8+0x1]
add    r8,0x2
cmp    r8,rcx
jae .T67
mov    r10d,DWORD PTR [rdi+r9*4]
mov    r11d,DWORD PTR [rdi+r8*4]
cmp    r10d,r11d
jb .T6a
mov    r8,r9
jmp .T6a
.T67:
mov    r8,r9
.T6a:
lea r9,[rdi+rdx*4]
mov r9d,DWORD PTR [r9]
mov    r10d,DWORD PTR [rdi+r8*4]
cmp    r9d,r10d
jae .T8b
mov    DWORD PTR [rdi+rdx*4],r10d
lea r11,[rdi+r8*4]
mov DWORD PTR [r11],r9d
mov    rdx,r8
jmp .T8e
.T8b:
mov    rdx,rcx
.T8e:
movabs r8,0x7fffffffffffffff
cmp    rdx,r8
jbe .T1f
jmp .Tc4
.Ta6:
mov    r15,QWORD PTR [rsp]
mov    rax,rdi
mov    rdx,rsi
jmp .Tce
.Tb5:
mov    r15,QWORD PTR [rsp]
mov    rax,rdi
mov    rdx,rsi
jmp .Tce
.Tc4:
mov    r15,QWORD PTR [rsp]
mov    rax,rdi
mov    rdx,rsi
.Tce:
add    rsp,0x8
ret
.Td3:
mov    eax,0x0
cmp    rdx,rsi
setbe  al
ret
.Tdf:
sub    rsp,0x20
mov    rax,rdx
shr    rax,1
mov    QWORD PTR [rsp],r12
mov    QWORD PTR [rsp+0x8],r13
mov    QWORD PTR [rsp+0x10],r14
mov    QWORD PTR [rsp+0x18],r15
mov    r12,rax
mov    r13,rdx
cmp    r12,0x0
je .T12b
.T10c:
sub    r12,0x1
mov    rdx,r12
mov    rcx,r13
call .T0
mov    rdi,rax
mov    rsi,rdx
cmp    r12,0x0
jne .T10c
.T12b:
mov    eax,0x1
cmp    rax,r13
jae .T16c
.T139:
mov    eax,DWORD PTR [rdi+r12*4]
sub    r13,0x1
mov    ecx,DWORD PTR [rdi+r13*4]
mov    DWORD PTR [rdi+r12*4],ecx
mov    DWORD PTR [rdi+r13*4],eax
mov    rdx,r12
mov    rcx,r13
call .T0
mov    rdi,rax
mov    rsi,rdx
mov    eax,0x1
cmp    rax,r13
jb .T139
.T16c:
mov    r12,QWORD PTR [rsp]
mov    r13,QWORD PTR [rsp+0x8]
mov    r14,QWORD PTR [rsp+0x10]
mov    r15,QWORD PTR [rsp+0x18]
mov    rax,rdi
mov    rdx,rsi
add    rsp,0x20
ret
heapsort:
call .Td3
cmp    eax,0x0
jne .Tdf
ud2
.size heapsort, .-heapsort
