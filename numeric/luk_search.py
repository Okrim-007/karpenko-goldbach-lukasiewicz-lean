# Traži binarnu formulu u (~, →^G) koja je jednaka Łukasiewiczevoj → istodobno za n = 4, 8, 16, 32.
import sys
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G
NS = (4, 8, 16, 32)
pts = [(n, x, y) for n in NS for x in range(n + 1) for y in range(n + 1)]
X = tuple(x for n, x, y in pts); Y = tuple(y for n, x, y in pts)
LUK = tuple(min(n, n - x + y) for n, x, y in pts)
targets = {"Ł→": LUK,
           "⊕": tuple(min(n, x + y) for n, x, y in pts),
           "max": tuple(max(x, y) for n, x, y in pts),
           "min": tuple(min(x, y) for n, x, y in pts)}
def neg(u): return tuple(n - a for (n, _, _), a in zip(pts, u))
def imp(u, w): return tuple(G(n, a, b) for (n, _, _), a, b in zip(pts, u, w))
by_size = {1: {X: "x", Y: "y"}}; seen = {X: "x", Y: "y"}
found = {}
MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 13
for s in range(2, MAX + 1):
    new = {}
    for u, f in by_size.get(s - 1, {}).items():
        v = neg(u)
        if v not in seen and v not in new: new[v] = "~" + f
    for a in range(1, s - 1):
        b = s - 1 - a
        for u, f in by_size.get(a, {}).items():
            for w, g in by_size.get(b, {}).items():
                v = imp(u, w)
                if v not in seen and v not in new: new[v] = f"({f} → {g})"
    by_size[s] = new; seen.update(new)
    for name, t in targets.items():
        if name not in found and t in new:
            found[name] = (s, new[t]); print(f"  {name}: veličina {s}: {new[t]}", flush=True)
    print(f"veličina {s}: novih {len(new)}, ukupno {len(seen)}", flush=True)
    if len(found) == len(targets) or len(seen) > 3_000_000: break
