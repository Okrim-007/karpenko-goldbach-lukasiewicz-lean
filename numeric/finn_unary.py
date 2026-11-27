"""Finn kroz Rosenbergov okvir — unarni isječak klona.
Za Ł_{n+1} i Mₙ(P): T1 = unarne term-funkcije (generirane iz x s ~ i →),
S = podsvemiri (zatvoreni skupovi), Pol1(S) = unarne funkcije koje čuvaju sve podsvemire.
Provjera: T1 == Pol1(S)? i struktura rešetke podsvemira (atomi)."""
import itertools, sys
def isprime(k): return k > 1 and all(k % d for d in range(2, int(k**0.5) + 1))

def imp_luk(n, x, y): return min(n, n - x + y)

def imp_P(P):
    def f(n, x, y):
        if 0 < x < y < n:
            if x + y < n: return x
            if x + y == n: return n if (x % 2 == y % 2 and P(x, y)) else x
            return y
        if 0 < x == y < n and x + y != n: return y
        return n if x <= y else n - x + y
    return f

def unary_terms(n, imp):
    start = tuple(range(n + 1))
    T = {start}; frontier = [start]
    while frontier:
        new = []
        for f in frontier:
            g = tuple(n - v for v in f)
            if g not in T: T.add(g); new.append(g)
        for f in list(T):
            for g in frontier:
                for a, b in ((f, g), (g, f)):
                    h = tuple(imp(n, a[i], b[i]) for i in range(n + 1))
                    if h not in T: T.add(h); new.append(h)
        frontier = new
    return T

def subuniverses(n, imp):
    res = []
    for r in range(1, n + 2):
        for S in itertools.combinations(range(n + 1), r):
            s = set(S)
            if all(n - x in s for x in s) and all(imp(n, x, y) in s for x in s for y in s):
                res.append(frozenset(s))
    return res

def gen(n, imp, v):
    s = {v}
    while True:
        t = s | {n - x for x in s} | {imp(n, x, y) for x in s for y in s}
        if t == s: return frozenset(s)
        s = t

def report(name, n, imp):
    T = unary_terms(n, imp)
    subs = subuniverses(n, imp)
    # f čuva sve podsvemire  <=>  f(x) ∈ Sg({x}) za svaki x
    cl = [gen(n, imp, x) for x in range(n + 1)]
    pol = 1
    for c in cl: pol *= len(c)
    assert all(all(f[x] in cl[x] for x in range(n + 1)) for f in T)
    # minimalni podsvemiri koji ne sadrže sve: "atomi" iznad generiranog-iz-ničega dijela
    proper = sorted((S for S in subs if len(S) < n + 1), key=len)
    print(f"{name:6} n={n:2} |T1|={len(T):6} |Pol1(S)|={pol}  "
          f"pravi podsvemiri: {[sorted(S) for S in proper]}")
    return T, subs

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    G = imp_P(lambda a, b: isprime(a) and isprime(b))
    for n in range(2, N + 1):
        report("Luk", n, imp_luk)
        report("Gold", n, G)
