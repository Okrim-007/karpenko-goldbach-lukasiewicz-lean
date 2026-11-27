import sys
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G
import sys as _s
n = int(_s.argv[1]); from clone_equiv import E as imp
ident = tuple(range(n + 1)); S = {ident}; order = [ident]; i = 0
while i < len(order) and len(S) < 8000:
    u = order[i]; i += 1
    for v in [tuple(n - c for c in u)] + [tuple(imp(n, a, b) for a, b in zip(u, w)) for w in order[:i]] \
            + [tuple(imp(n, b, a) for a, b in zip(u, w)) for w in order[:i]]:
        if v not in S: S.add(v); order.append(v)
base = list(S)
# zatvori skup pod kompozicijom f∘h (f, h iz baze ograničeno): unarni termi su zatvoreni pod kompozicijom
comp = set(base)
small = base[:600]
for f in small:
    for h in base:
        comp.add(tuple(f[h[x]] for x in range(n + 1)))
supports = {frozenset(x for x in range(n + 1) if f[x] == n) for f in comp}
sig = {x: tuple(x in A for A in supports) for x in range(n + 1)}
classes = {}
for x, k in sig.items(): classes.setdefault(k, []).append(x)
print(f"∅ n={n}: |termi| = {len(comp)}; atomi: {sorted(classes.values())}")
