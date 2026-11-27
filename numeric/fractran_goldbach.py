"""A FRACTRAN program that halts iff Goldbach's conjecture fails.

Pipeline: Minsky register machine (assembler with macros) -> FRACTRAN (Conway 1987).
Registers live in exponents of small primes, the program counter in a 'state' prime.
  inc r; goto a            ->  a*p_r / q
  if r>0: r--, goto a       ->  a / (q*p_r)     (listed first)
  else goto b               ->  b / q
  goto a                    ->  a / q
  halt                      ->  (no fraction with q in the denominator)
Search: for n = n0, n0+s, ...: for p = 2, 3, ... while p <= n-p: if p and n-p prime -> next n.
If no p works, HALT with n in register N.   n0=4, s=2 is Goldbach.
"""
import sys
from fractions import Fraction


def primes(k):
    out, c = [], 2
    while len(out) < k:
        if all(c % d for d in range(2, int(c ** .5) + 1)): out.append(c)
        c += 1
    return out


class Asm:
    def __init__(self):
        self.code, self.labels, self.k = [], {}, 0

    def fresh(self, s="L"):
        self.k += 1; return f"{s}{self.k}"

    def mark(self, l): self.labels[l] = len(self.code)
    def inc(self, r, nxt=None): self.code.append(("inc", r, nxt))
    def dec(self, r, z, nz=None): self.code.append(("dec", r, nz, z))   # if r>0: r--, nz; else z
    def jmp(self, l): self.code.append(("jmp", l))
    def halt(self): self.code.append(("halt",))

    # ---- macros (no instruction ever targets itself) ----
    def clear(self, r):
        top, done = self.fresh(), self.fresh()
        self.mark(top); self.dec(r, z=done); self.jmp(top); self.mark(done)

    def copy(self, src, dst, tmp):          # dst := src (src preserved)
        self.clear(dst); self.clear(tmp)
        a, b, c = self.fresh(), self.fresh(), self.fresh()
        self.mark(a); self.dec(src, z=b); self.inc(dst); self.inc(tmp); self.jmp(a)
        self.mark(b); self.dec(tmp, z=c); self.inc(src); self.jmp(b)
        self.mark(c)

    def sub(self, a_, b_, tmp):             # a_ := max(a_ - b_, 0), b_ preserved
        x, y, z = self.fresh(), self.fresh(), self.fresh()
        self.clear(tmp)
        self.mark(x); self.dec(b_, z=y); self.inc(tmp); self.dec(a_, z=x); self.jmp(x)
        self.mark(y); self.dec(tmp, z=z); self.inc(b_); self.jmp(y)
        self.mark(z)

    def le(self, a_, b_, yes, no):          # goto yes if a_ <= b_ else no (uses A, B)
        self.copy(a_, "A", "T"); self.copy(b_, "B", "T")
        top, = [self.fresh()]
        self.mark(top)
        self.dec("A", z=yes)                # a exhausted first (or together): a <= b
        self.dec("B", z=no)
        self.jmp(top)


def build(n0, step):
    a = Asm()
    # isprime written out explicitly (macros with branches)
    def isprime(x, yes, no):
        loopd, divchk, outer, inner, restore, nextd = (a.fresh("P") for _ in range(6))
        a.clear("D"); a.inc("D"); a.inc("D")
        a.mark(loopd)
        a.copy(x, "E", "T"); a.sub("E", "D", "T")                # E = x - d  (d <= x)
        a.dec("E", z=yes); a.jmp(divchk)                          # E = 0 -> d = x -> prime
        a.mark(divchk); a.copy(x, "R", "T")
        a.mark(outer)                        # R is a multiple-so-far test
        a.dec("R", z=no, nz=restore)         # R = 0 at a block boundary -> d | x -> composite
        a.mark(restore); a.inc("R")          # undo the probe
        a.copy("D", "S", "T")
        a.mark(inner)
        mid = a.fresh("P")
        a.dec("S", z=outer, nz=mid)          # whole block of d subtracted -> next block
        a.mark(mid); a.dec("R", z=nextd); a.jmp(inner)   # R ran out mid-block -> d does not divide
        a.mark(nextd); a.inc("D"); a.jmp(loopd)

    for _ in range(n0): a.inc("N")
    loop_n, loop_p, ok1, ok2, next_p, cont = (a.fresh("M") for _ in range(6))
    a.mark(loop_n)
    a.clear("P"); a.inc("P"); a.inc("P")
    a.mark(loop_p)
    a.copy("N", "Q", "T"); a.sub("Q", "P", "T")                  # Q = n - p
    a.le("P", "Q", yes=cont, no="HALT")                         # p > n - p: no pair -> halt
    a.mark(cont)
    isprime("P", ok1, next_p)
    a.mark(ok1)
    isprime("Q", ok2, next_p)
    a.mark(ok2)                                                 # n = p + q found
    for _ in range(step): a.inc("N")
    a.jmp(loop_n)
    a.mark(next_p); a.inc("P"); a.jmp(loop_p)
    a.mark("HALT"); a.halt()
    return a


def resolve(a):
    code = []
    for i, ins in enumerate(a.code):
        f = lambda t: i + 1 if t is None else a.labels[t]
        if ins[0] == "inc": code.append(("inc", ins[1], f(ins[2])))
        elif ins[0] == "dec": code.append(("dec", ins[1], f(ins[2]), f(ins[3])))
        elif ins[0] == "jmp": code.append(("jmp", f(ins[1])))
        else: code.append(("halt",))
    for i, ins in enumerate(code):
        assert i not in ins[2:] if ins[0] != "inc" else ins[2] != i, ("self-loop", i, ins)
    return code


def run_rm(code, regs, max_steps, watch=None):
    pc, steps = 0, 0
    while steps < max_steps:
        ins = code[pc]; steps += 1
        if ins[0] == "halt": return "halt", regs, steps
        if ins[0] == "inc": regs[ins[1]] = regs.get(ins[1], 0) + 1; pc = ins[2]
        elif ins[0] == "jmp": pc = ins[1]
        else:
            if regs.get(ins[1], 0) > 0: regs[ins[1]] -= 1; pc = ins[2]
            else: pc = ins[3]
        if watch: watch(pc, regs)
    return "running", regs, steps


def to_fractran(code):
    regs = sorted({ins[1] for ins in code if ins[0] in ("inc", "dec")})
    pr = primes(len(regs) + len(code))
    rp = dict(zip(regs, pr)); sp = pr[len(regs):]
    fr = []
    for i, ins in enumerate(code):
        q = sp[i]
        if ins[0] == "inc": fr.append(Fraction(sp[ins[2]] * rp[ins[1]], q))
        elif ins[0] == "jmp": fr.append(Fraction(sp[ins[1]], q))
        elif ins[0] == "dec":
            fr.append(Fraction(sp[ins[2]], q * rp[ins[1]])); fr.append(Fraction(sp[ins[3]], q))
    return fr, rp, sp


def run_fractran(fr, N, max_steps, on_step=None):
    steps = 0
    while steps < max_steps:
        for f in fr:
            if (N * f.numerator) % f.denominator == 0:
                N = N * f.numerator // f.denominator; break
        else:
            return "halt", N, steps
        steps += 1
        if on_step: on_step(N)
    return "running", N, steps


def vp(N, p):
    k = 0
    while N % p == 0: N //= p; k += 1
    return k


if __name__ == "__main__":
    # 0) interpreter check on Conway's PRIMEGAME: powers of 2 are 2^prime
    PG = [Fraction(a, b) for a, b in [(17, 91), (78, 85), (19, 51), (23, 38), (29, 33), (77, 29), (95, 23),
                                      (77, 19), (1, 17), (11, 13), (13, 11), (15, 14), (15, 2), (55, 1)]]
    seen = []
    def pg(N):
        if N & (N - 1) == 0: seen.append(N.bit_length() - 1)
    run_fractran(PG, 2, 60000, pg)
    print("PRIMEGAME exponents of 2:", seen)

    # 1) test machine: odd n from 5 must halt at n = 11
    code = resolve(build(5, 2)); fr, rp, sp = to_fractran(code)
    st, regs, k = run_rm(code, {}, 10 ** 7)
    print(f"test (n0=5, step 2): RM {st} with N={regs.get('N')} after {k} steps")
    st, N, k = run_fractran(fr, sp[0], 10 ** 7)
    print(f"test (n0=5, step 2): FRACTRAN {st} after {k} steps, N-register = {vp(N, rp['N'])}")

    # 2) the Goldbach machine
    code = resolve(build(4, 2)); fr, rp, sp = to_fractran(code)
    print(f"Goldbach machine: {len(code)} instructions, {len(fr)} fractions, "
          f"{len(rp)} registers {rp}, start N = {sp[0]}")
    print("first fractions:", ", ".join(str(f) for f in fr[:8]), "...")
    with open("goldbach_fractran.txt", "w") as fh:
        fh.write(f"# start {sp[0]}; registers {rp}\n" + "\n".join(str(f) for f in fr) + "\n")
    # literal FRACTRAN run: record the n-register each time it changes
    reached = []
    last = [0]
    def obs(N):
        e = vp(N, rp["N"]) if N % rp["N"] == 0 else 0
        if e != last[0]: last[0] = e; reached.append(e)
    LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 3 * 10 ** 5
    st, N, k = run_fractran(fr, sp[0], LIM, obs)
    print(f"FRACTRAN Goldbach run: {st} after {k} steps; n verified up to {max(reached) - 2}")
    # cross-check with register machine for longer
    st, regs, k = run_rm(code, {}, 3 * 10 ** 7)
    print(f"RM Goldbach run: {st} after {k} steps; n reached {regs.get('N')}")
