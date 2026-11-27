"""Reproduces Observation obs:literal (tex lines 138-145) of karpenko_note_v20 in Python
(independently of the ErgoAI model ergo/karpenko.ergo), for 3 <= n <= 64:

  U = ~((x->y) -> ~(x->y)) -> (~(x->y) -> (x->y))
  is a tautology of the literal matrix M^{G,lit}_{n+1} for every even n and for n = 3;
  for n = 27, 45, 63 there is no tautology; for the remaining odd n the two criteria
  of the note (U holds / some Sg({v}) omits n) are inconclusive.

The script prints the same three lists as the ErgoAI model (verdicts taut / no_taut / open
for the matrices e, glit, gnat).

It also prints a fourth column, "exact". This is the one-generator criterion
(repro_common.has_tautology). It is exact for any matrix with 0 -> y = n and x -> n = n,
and all three matrices have that property. It therefore decides the cases the note leaves
open; see the printed list.

Usage: python repro_literal_U.py [NMIN=3] [NMAX=64]
"""
import sys
from repro_common import impE, impG, impGlit, table, sg1, has_tautology

KINDS = {"e": impE, "glit": impGlit, "gnat": impG}


def U_holds(n, T):
    neg = lambda z: n - z
    for x in range(n + 1):
        for y in range(n + 1):
            z = T[x][y]                                  # z = x -> y
            u = T[neg(T[z][neg(z)])][T[neg(z)][z]]       # ~(z -> ~z) -> (~z -> z)
            if u != n:
                return False
    return True


def main():
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    b = int(sys.argv[2]) if len(sys.argv) > 2 else 64
    for kname, imp in KINDS.items():
        verdict = {"taut": [], "no_taut": [], "open": []}
        exact_taut, exact_no = [], []
        for n in range(a, b + 1):
            T = table(n, imp)
            refuted = any(n not in sg1(n, T, v) for v in range(n + 1))
            if U_holds(n, T):
                verdict["taut"].append(n)
            elif refuted:
                verdict["no_taut"].append(n)
            else:
                verdict["open"].append(n)
            (exact_taut if has_tautology(n, T) else exact_no).append(n)
        print(f"[{kname}] U tautology: {verdict['taut']}")
        print(f"[{kname}] refuted (some Sg(v) omits n): {verdict['no_taut']}")
        print(f"[{kname}] open by these two criteria: {verdict['open']}")
        print(f"[{kname}] exact criterion -> tautology exists for: {exact_taut}")
        print(f"[{kname}] exact criterion -> no tautology for:     {exact_no}")
        print()


if __name__ == "__main__":
    main()
