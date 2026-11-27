# Jednolika obitelj: nosači {u : g^j(h(u)) = n}, h iz kompozicija {~, U, g} dubine ≤ D,
# U(u) = u → ~u, g(u) = ~u → u. Razdvajaju li točke za n = 2^k?
import sys, itertools
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E
def run(n, imp, name, D):
    g = lambda u: imp(n, n - u, u); U = lambda u: imp(n, u, n - u); neg = lambda u: n - u
    maps = {"~": neg, "U": U, "g": g}
    hs = {"": lambda u: u}
    for d in range(D):
        for w in list(hs):
            for k, f in maps.items():
                if len(w) == d: hs[w + k] = (lambda h, f: (lambda u: f(h(u))))(hs[w], f)
    sup = set()
    for w, h in hs.items():
        for j in range(3 * n.bit_length() + 2):
            def gj(u, j=j):
                for _ in range(j): u = g(u)
                return u
            sup.add(frozenset(u for u in range(n + 1) if gj(h(u)) == n))
    sig = {}
    for u in range(n + 1): sig.setdefault(tuple(u in A for A in sup), []).append(u)
    bad = [c for c in sig.values() if len(c) > 1]
    print(f"{name} n={n:3} D={D}: |h|={len(hs)}, nerazdvojeno: {bad[:6]}{' ...' if len(bad) > 6 else ''}", flush=True)
    return not bad
for D in (1, 2, 3, 4):
    for n in (8, 16, 32, 64, 128):
        run(n, G, "G", D); run(n, E, "∅", D)
