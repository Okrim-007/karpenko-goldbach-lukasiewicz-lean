# Za n = 2^k: B = s^N, s(u) = ~(u → ~u). Nosači {u : f(u) = n} unarnih terma f generiraju
# Booleovu algebru (B∘f je term; AND = m, NOT = ~). Ako su atomi jednočlani, χ_a su termi,
# pa (konstrukcija iz disc_construct.py) diskriminator postoji.
import sys
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, imp_P

def run(n, imp, name, pool_cap=20000):
    s = lambda u: n - imp(n, u, n - u)
    def B(u):
        for _ in range(4 * n): u = s(u)
        return u
    okB = all(B(u) == (n if u == n else 0) for u in range(n + 1))
    ident = tuple(range(n + 1)); S = {ident}; order = [ident]; i = 0
    while i < len(order) and len(S) < pool_cap:
        u = order[i]; i += 1
        for v in [tuple(n - c for c in u)] + [tuple(imp(n, a, b) for a, b in zip(u, w)) for w in order[:i]] \
                + [tuple(imp(n, b, a) for a, b in zip(u, w)) for w in order[:i]]:
            if v not in S: S.add(v); order.append(v)
    supports = {frozenset(x for x in range(n + 1) if f[x] == n) for f in S}
    # atomi Booleove algebre generirane nosačima: klase ekvivalencije "isti potpis"
    sig = {x: tuple(x in A for A in supports) for x in range(n + 1)}
    classes = {}
    for x, k in sig.items(): classes.setdefault(k, []).append(x)
    atoms = sorted(classes.values())
    print(f"{name:3} n={n:2}: B=s^N radi: {okB}; |bazen| = {len(S)}; atomi: {atoms}", flush=True)

for n in (4, 8, 16):
    run(n, G, "G")
for n in (6, 12):
    run(n, imp_P(lambda a, b: True), "sve")
run(6, G, "G")
