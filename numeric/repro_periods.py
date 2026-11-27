"""Reproduces tex line 788 of karpenko_note_v20 (Proposition prop:periods, Theorem thm:odd):

  "The formula was checked against direct computation of all cycles for 3 <= n <= 3000,
   both with the Goldbach clause and with no number regarded as prime."

For every n, the cycles of the revision map g(x) = ~x ->G x on {0..n} are computed directly.
The multiset of their lengths, without the fixed points 0 and n, is compared with the
prediction from the odd part m of n = 2^v m:
  one cycle of length |O| + #{a in O : a > m/4} for each orbit O of multiplication by 2 on
  C_m = (Z/m \\ {0})/{+-1}, with representatives a in {1..(m-1)/2}  (no cycles if m = 1).
The examples m = 3, 5, 7, 9, 15 of the note are printed as well.

Usage: python repro_periods.py [NMAX=3000]
"""
import sys
from collections import Counter
from repro_common import impG, isprime, noprime


def cycle_lengths(n, prime):
    g = [impG(n, n - x, x, prime) for x in range(n + 1)]
    # standard O(n) cycle detection in a functional graph (colour: 0 new, 1 on path, 2 done)
    colour = [0] * (n + 1)
    seen_cycle = set()
    lengths = []
    for x0 in range(n + 1):
        path, x = [], x0
        while colour[x] == 0:
            colour[x] = 1
            path.append(x)
            x = g[x]
        if colour[x] == 1:                    # closed a new cycle
            cyc = path[path.index(x):]
            seen_cycle.update(cyc)
            lengths.append(len(cyc))
        for y in path:
            colour[y] = 2
    return g, seen_cycle, lengths


def predicted(m):
    if m == 1:
        return []
    rep = lambda a: min(a % m, (-a) % m)
    done, out = set(), []
    for a in range(1, (m - 1) // 2 + 1):
        if a in done:
            continue
        O, b = [], a
        while b not in O:
            O.append(b)
            b = rep(2 * b)
        done.update(O)
        out.append(len(O) + sum(1 for b in O if 4 * b > m))
    return out


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    for name, prime in (("Goldbach clause", isprime), ("no primes", noprime)):
        bad = 0
        for n in range(3, NMAX + 1):
            g, per, lens = cycle_lengths(n, prime)
            assert g[0] == 0 and g[n] == n
            nontriv = sorted(L for L in lens if L > 1)
            fixed = sorted(x for x in per if g[x] == x)
            ok = (fixed == [0, n]) and Counter(nontriv) == Counter(predicted(odd_part(n)))
            if not ok:
                bad += 1
                if bad <= 10:
                    print(f"  MISMATCH n={n}: fixed={fixed} cycles={nontriv} "
                          f"predicted={sorted(predicted(odd_part(n)))}")
        print(f"{name}: 3 <= n <= {NMAX}, mismatches: {bad}")
    print("examples (m: set of periods):",
          {m: sorted(set(predicted(m))) for m in (3, 5, 7, 9, 15)})
    # power-of-two check: no non-trivial cycle iff n = 2^k
    pw = [n for n in range(3, NMAX + 1) if not predicted(odd_part(n))]
    print("n with only fixed points are exactly the powers of 2:",
          pw == [2 ** k for k in range(2, 13) if 2 ** k <= NMAX])


if __name__ == "__main__":
    main()
