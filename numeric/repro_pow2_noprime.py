"""Reproduces tex lines 195-216 of karpenko_note_v20:

  Theorem: for n = 2^k the formula  g^(2k)(x) -> g^(2k)(x),  g(x) = ~x -> x,
  is a tautology of M^G_{n+1};  "The same formula is a tautology also in the matrix
  where no number is regarded as prime (checked for n <= 2048)".

The check covers every n = 2^k <= NMAX in both matrices. As a control it also confirms
Lemma lem:g for all 3 <= n <= NMAX_LEMMA, and checks that for n not a power of 2 the
formula (with k = ceil(log2 n)) is NOT a tautology, as Theorem thm:obstruction predicts.

Usage: python repro_pow2_noprime.py [NMAX=2048] [NMAX_LEMMA=600]
"""
import sys
from repro_common import impG, isprime, noprime


def formula_values(n, k, prime):
    g = lambda x: impG(n, n - x, x, prime)
    vals = []
    for x in range(n + 1):
        y = x
        for _ in range(2 * k):
            y = g(y)
        vals.append(impG(n, y, y, prime))
    return vals


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2048
    NL = int(sys.argv[2]) if len(sys.argv) > 2 else 600
    for name, prime in (("Goldbach clause", isprime), ("no primes", noprime)):
        res = {}
        k = 1
        while 2 ** k <= NMAX:
            n = 2 ** k
            res[n] = all(v == n for v in formula_values(n, k, prime))
            k += 1
        print(f"{name}: g^(2k)(x) -> g^(2k)(x) tautology for n = 2^k <= {NMAX}:",
              all(res.values()), res)
        # Lemma lem:g
        badL = []
        for n in range(3, NL + 1):
            g = lambda x: impG(n, n - x, x, prime)
            ok = g(0) == 0 and g(n) == n
            ok &= all(g(x) == 2 * x for x in range(1, (n + 1) // 2) if 2 * x < n)
            ok &= all(g(x) in (n - x, n) for x in range(n // 2 + 1, n) if 2 * x > n)
            if n % 2 == 0:
                ok &= g(n // 2) == n
            if not ok:
                badL.append(n)
        print(f"  Lemma lem:g, 3 <= n <= {NL}: failures {badL}")
        # control: not a tautology when n is not a power of 2
        fails = [n for n in range(3, NL + 1) if n & (n - 1)
                 and all(v == n for v in formula_values(n, (n - 1).bit_length(), prime))]
        print(f"  control, n not a power of 2 (3..{NL}) where the formula is nevertheless a"
              f" tautology: {fails}")


if __name__ == "__main__":
    main()
