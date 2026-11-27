# Jesu li Mₙ(G) i Mₙ(∅) term-ekvivalentni?  (1) isti podsvemiri; (2) lokalna interpolacija:
# za K točaka (x_i, y_i) leži li (imp_B(x_i,y_i))_i u Sg_A((x_i),(y_i)) ⊆ M^K  (klon od A).
import sys, itertools, random
sys.stdout.reconfigure(encoding="utf-8")
def isprime(k): return k > 1 and all(k % d for d in range(2, int(k**0.5) + 1))
def imp_P(P):
    def f(n, x, y):
        if 0 < x < y < n:
            if x + y < n: return x
            if x + y == n: return n if (x % 2 == y % 2 and P(x, y)) else x
            return y
        if 0 < x == y < n and x + y != n: return y
        return n if x <= y else n - x + y
    return f
G = imp_P(lambda a, b: isprime(a) and isprime(b)); E = imp_P(lambda a, b: False)

def sg(n, imp, gens):
    S = set(gens); front = list(S)
    while front:
        new = []
        def add(u):
            if u not in S: S.add(u); new.append(u)
        for x in front:
            add(tuple(n - c for c in x))
            for y in list(S):
                add(tuple(imp(n, a, b) for a, b in zip(x, y)))
                add(tuple(imp(n, b, a) for a, b in zip(x, y)))
        front = new
    return S

def subuniverses(n, imp):
    out = set()
    for m in range(1 << (n + 1)):
        S = [x for x in range(n + 1) if m >> x & 1]
        if all(n - x in S for x in S) and all(imp(n, x, y) in S for x in S for y in S):
            out.add(frozenset(S))
    return out

def interp(n, A, B, K, samples=None, rng=random.Random(1)):
    pts = [(x, y) for x in range(n + 1) for y in range(n + 1)]
    diff = [p for p in pts if A(n, *p) != B(n, *p)]
    bad = 0; tested = 0
    combos = ((d,) + rest for d in diff for rest in itertools.combinations(pts, K - 1))
    if samples:
        combos = [(rng.choice(diff),) + tuple(rng.sample(pts, K - 1)) for _ in range(samples)]
    for c in combos:
        X = tuple(p[0] for p in c); Y = tuple(p[1] for p in c)
        if tuple(B(n, *p) for p in c) not in sg(n, A, [X, Y]): bad += 1
        tested += 1
    return len(diff), tested, bad

if __name__ == "__main__":
    for n in range(4, 17, 2):
        same = subuniverses(n, G) == subuniverses(n, E)
        print(f"n={n:2}: isti podsvemiri G/∅: {same}", flush=True)
    for n in range(4, 23, 2):
        for K in (1, 2):
            r1 = interp(n, E, G, K); r2 = interp(n, G, E, K)
            print(f"n={n:2} K={K}: G iz ∅ (razl, test, loše) {r1};  ∅ iz G {r2}", flush=True)
