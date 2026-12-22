// Runs single instructions on this processor, for hardware.py.
//
//     hardware describe            what CPUID says, as text
//     hardware run < CASES         a `struct machine` in and a `struct outcome` out for each case
//
// Everything stays in user mode. A case starts by returning from a signal handler whose saved
// registers were replaced, and ends in the handler again, at an INT3 or a fault. So the kernel loads
// and saves all of the registers, and the case never runs together with the code of this program.
// Limits on time and memory hold for the whole process, and a timer ends a case that hangs.
#define _GNU_SOURCE
#include <cpuid.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <ucontext.h>
#include <unistd.h>

#define PAGE 4096
#define PAGES 4
static const uint64_t base[PAGES] = {0x100000, 0x200000, 0x201000, 0x300000};
static const uint64_t guard[] = {0xFF000, 0x101000, 0x1FF000, 0x202000, 0x2FF000, 0x301000};

struct machine {
  uint64_t gpr[16], rip, flags, fs, gs;
  uint32_t mxcsr;
  uint16_t fcw, fsw, ftw, fop;
  uint32_t zero;
  uint64_t fip, fdp;
  uint8_t st[8][16];
  uint64_t mask[8];
  uint8_t vec[32][64];
  uint64_t access[PAGES];
  uint8_t page[PAGES][PAGE];
};
struct outcome {
  uint64_t trap, error, address;
  struct machine after;
};

static struct machine now;
static struct outcome out;
static int started;
static unsigned at_ymm, at_mask, at_zmm, at_high;
// Used by `entry`, which must not run C before the bases of FS and GS are back.
uint64_t own_fs, own_gs, seen_fs, seen_gs, next_fs, next_gs;
void entry(int, siginfo_t *, void *);
__asm__(".text\n"
        "entry:\n"
        "  subq $8, %rsp\n"
        "  rdfsbase %rax\n  movq %rax, seen_fs(%rip)\n"
        "  rdgsbase %rax\n  movq %rax, seen_gs(%rip)\n"
        "  movq own_fs(%rip), %rax\n  wrfsbase %rax\n"
        "  movq own_gs(%rip), %rax\n  wrgsbase %rax\n"
        "  call handle\n"
        "  movq next_fs(%rip), %rax\n  wrfsbase %rax\n"
        "  movq next_gs(%rip), %rax\n  wrgsbase %rax\n"
        "  addq $8, %rsp\n"
        "  ret\n");

static void fail(const char *what) { perror(what); _exit(2); }
static void whole(ssize_t (*move)(int, void *, size_t), int file, void *p, size_t n) {
  for (size_t done = 0; done < n;) {
    ssize_t k = move(file, (char *)p + done, n - done);
    if (k == 0 && done == 0 && file == 0) _exit(0);
    if (k <= 0) fail("cases");
    done += k;
  }
}
static ssize_t put(int file, void *p, size_t n) { return write(file, p, n); }
static void protect(uint64_t a, int access) {
  int p = (access & 4 ? PROT_READ : 0) | (access & 2 ? PROT_WRITE : 0) | (access & 1 ? PROT_EXEC : 0);
  if (mprotect((void *)a, PAGE, p)) fail("mprotect");
}

static const int order[16] = {REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP, REG_RSI, REG_RDI,
                              REG_R8, REG_R9, REG_R10, REG_R11, REG_R12, REG_R13, REG_R14, REG_R15};

// Copy the vector and mask registers from or to an XSAVE area.
static void vectors(struct machine *m, uint8_t *area, uint64_t have, int load) {
#define MOVE(ours, theirs, n) (load ? memcpy(theirs, ours, n) : memcpy(ours, theirs, n))
  for (int i = 0; i < 32; i++) {
    if (i < 16) {
      if (have & 2) MOVE(m->vec[i], area + 160 + 16 * i, 16);
      if (have & 4) MOVE(m->vec[i] + 16, area + at_ymm + 16 * i, 16);
      if (have & 64) MOVE(m->vec[i] + 32, area + at_zmm + 32 * i, 32);
    } else if (have & 128) MOVE(m->vec[i], area + at_high + 64 * (i - 16), 64);
    if (i < 8 && have & 32) MOVE(&m->mask[i], area + at_mask + 8 * i, 8);
  }
}

__attribute__((used)) void handle(int signal, siginfo_t *info, void *context) {
  (void)info;
  ucontext_t *u = context;
  greg_t *g = u->uc_mcontext.gregs;
  struct _libc_fpstate *f = u->uc_mcontext.fpregs;
  uint8_t *area = (uint8_t *)f;
  // What the kernel saved (its marks in the FXSAVE area say so), and what was not in its first state.
  uint64_t saved, live;
  uint32_t magic;
  memcpy(&magic, area + 464, 4);
  memcpy(&saved, area + 472, 8);
  memcpy(&live, area + 512, 8);
  if (magic != 0x46505853) { fputs("the kernel saves no vector state\n", stderr); _exit(2); }
  if (started) {
    struct machine *m = &out.after;
    memset(&out, 0, sizeof out);
    out.trap = signal == SIGALRM ? 1000 : (uint64_t)g[REG_TRAPNO];
    out.error = g[REG_ERR];
    out.address = g[REG_CR2];
    for (int i = 0; i < 16; i++) m->gpr[i] = g[order[i]];
    m->rip = g[REG_RIP];
    m->flags = g[REG_EFL];
    m->fs = seen_fs;
    m->gs = seen_gs;
    m->mxcsr = f->mxcsr;
    m->fcw = 0x37F;
    if (live & 1) {
      m->fcw = f->cwd; m->fsw = f->swd; m->ftw = f->ftw & 0xFF; m->fop = f->fop; m->fip = f->rip; m->fdp = f->rdp;
      memcpy(m->st, f->_st, sizeof m->st);
    }
    vectors(m, area, saved & live, 0);
    for (int i = 0; i < PAGES; i++) {
      protect(base[i], 4);
      memcpy(m->page[i], (void *)base[i], PAGE);
    }
    whole(put, 1, &out, sizeof out);
  }
  started = 1;
  whole(read, 0, &now, sizeof now);
  for (int i = 0; i < PAGES; i++) {
    protect(base[i], 6);
    memcpy((void *)base[i], now.page[i], PAGE);
    protect(base[i], now.access[i]);
  }
  for (int i = 0; i < 16; i++) g[order[i]] = now.gpr[i];
  g[REG_RIP] = now.rip;
  g[REG_EFL] = now.flags;
  next_fs = now.fs;
  next_gs = now.gs;
  f->mxcsr = now.mxcsr;
  f->cwd = now.fcw; f->swd = now.fsw; f->ftw = now.ftw; f->fop = now.fop; f->rip = now.fip; f->rdp = now.fdp;
  memcpy(f->_st, now.st, sizeof now.st);
  live |= saved & (1 | 2 | 4 | 32 | 64 | 128);
  memcpy(area + 512, &live, 8);
  vectors(&now, area, saved, 1);
  struct itimerval soon = {.it_value = {.tv_usec = 500000}};
  setitimer(ITIMER_REAL, &soon, NULL);
}

static void describe(void) {
  static const unsigned leaves[][2] = {{0, 0}, {1, 0}, {7, 0}, {7, 1}, {7, 2}, {0xD, 0}, {0xD, 1}, {0x14, 0}, {0x19, 0}, {0x1D, 0}, {0x1E, 0}, {0x1E, 1},
                                       {0x24, 0}, {0x24, 1}, {0x40000000, 0}, {0x80000000, 0}, {0x80000001, 0}, {0x80000002, 0}, {0x80000003, 0},
                                       {0x80000004, 0}, {0x80000007, 0}, {0x80000008, 0}, {0x8000000A, 0}, {0x80000021, 0}};
  for (unsigned i = 0; i < sizeof leaves / sizeof *leaves; i++) {
    unsigned a = 0, b = 0, c = 0, d = 0, leaf = leaves[i][0];
    // The hypervisor's own leaves have no maximum of their own to ask for.
    if (leaf >> 16 == 0x4000 || leaf <= __get_cpuid_max(leaf & 0x80000000, NULL)) __cpuid_count(leaf, leaves[i][1], a, b, c, d);
    printf("%x %x %x %x %x %x\n", leaf, leaves[i][1], a, b, c, d);
  }
}

int main(int argc, char **argv) {
  if (argc == 2 && !strcmp(argv[1], "describe")) { describe(); return 0; }
  if (argc != 2 || strcmp(argv[1], "run")) { fputs("usage: hardware describe|run\n", stderr); return 2; }
  if (!(getauxval(AT_HWCAP2) & 2)) { fputs("user code may not set the bases of FS and GS here\n", stderr); return 2; }
  const struct rlimit time = {60, 60}, memory = {256 << 20, 256 << 20}, none = {0, 0};
  if (setrlimit(RLIMIT_CPU, &time) || setrlimit(RLIMIT_AS, &memory) || setrlimit(RLIMIT_CORE, &none)) fail("setrlimit");
  unsigned a, c, d;
  __cpuid_count(0xD, 2, a, at_ymm, c, d);
  __cpuid_count(0xD, 5, a, at_mask, c, d);
  __cpuid_count(0xD, 6, a, at_zmm, c, d);
  __cpuid_count(0xD, 7, a, at_high, c, d);
  const int flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE;
  for (int i = 0; i < PAGES; i++)
    if (mmap((void *)base[i], PAGE, PROT_NONE, flags, -1, 0) != (void *)base[i]) fail("mmap");
  for (unsigned i = 0; i < sizeof guard / sizeof *guard; i++)
    if (mmap((void *)guard[i], PAGE, PROT_NONE, flags, -1, 0) != (void *)guard[i]) fail("mmap");
  static uint8_t alternate[1 << 17];
  const stack_t stack = {.ss_sp = alternate, .ss_size = sizeof alternate};
  if (sigaltstack(&stack, NULL)) fail("sigaltstack");
  struct sigaction action = {.sa_sigaction = entry, .sa_flags = SA_SIGINFO | SA_ONSTACK};
  sigfillset(&action.sa_mask);
  const int signals[] = {SIGTRAP, SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGALRM};
  for (int i = 0; i < 6; i++)
    if (sigaction(signals[i], &action, NULL)) fail("sigaction");
  __asm__ volatile("rdfsbase %0\n rdgsbase %1" : "=r"(own_fs), "=r"(own_gs));
  __asm__ volatile("int3");
  return 2;
}
