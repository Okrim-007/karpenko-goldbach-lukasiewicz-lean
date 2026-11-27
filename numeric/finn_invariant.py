"""Traži invarijante Mₙ(G) osim podsvemira: podsvemiri od M² generirani jednim parom (a,b).
Ako je Sg((a,b)) ≠ Sg(a)×Sg(b) (i nije graf nečega trivijalnog), to je dodatna binarna relacija."""
import sys
sys.path.insert(0, ".")
from finn_unary import imp_P, imp_luk, gen, isprime, unary_terms

def sg_tuple(n, imp, t):
    S = {t}
    while True:
        new = set(S) | {tuple(n - c for c in x) for x in S}
        for x in S:
            for y in S:
                new.add(tuple(imp(n, a, b) for a, b in zip(x, y)))
        if new == S: return frozenset(S)
        S = new

G = imp_P(lambda a, b: isprime(a) and isprime(b))
for n in map(int, sys.argv[1:] or ["3", "6"]):
    print(f"--- n={n}")
    for a in range(n + 1):
        for b in range(a + 1, n + 1):
            R = sg_tuple(n, G, (a, b))
            full = {(x, y) for x in gen(n, G, a) for y in gen(n, G, b)}
            if R != full:
                print(f"Sg({a},{b}) = {sorted(R)}   (|Sg a × Sg b| = {len(full)})")
