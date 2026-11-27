# Unutarnji izomorfizmi Sg(g) → Sg(v): homomorfizam je određen slikom generatora;
# gradimo preslikavanje termom po termom i provjeravamo dobru definiranost i bijektivnost.
import sys
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, subuniverses
def hom(n, imp, g, v):
    f = {g: v}; front = [g]
    while front:
        new = []
        for x in front:
            cand = [(n - x, n - f[x])]
            for y in list(f):
                cand += [(imp(n, x, y), imp(n, f[x], f[y])), (imp(n, y, x), imp(n, f[y], f[x]))]
            for a, b in cand:
                if a in f:
                    if f[a] != b: return None
                else: f[a] = b; new.append(a)
        front = new
    return f
for n in (8, 16):
    for name, imp in (("G", G), ("∅", E)):
        subs = subuniverses(n, imp); found = []
        for S in subs:
            for g in S:
                for v in range(n + 1):
                    f = hom(n, imp, g, v)
                    if f and set(f) == set(S) and len(set(f.values())) == len(S) and frozenset(f.values()) in subs \
                            and any(f[x] != x for x in f):
                        found.append((sorted(S), g, v))
        print(f"{name} n={n}: podalgebre {sorted(map(len, subs))}; netrivijalni unutarnji izomorfizmi: {found}")
