# (1) unutarnji izomorfizmi (izomorfizmi među podalgebrama) za Mₙ(G) i Mₙ(∅);
# (2) potraga za ternarnim diskriminatorom t(x,y,z) = z ako x=y, inače x (Pixley: kvaziprimalnost).
import sys, itertools
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, subuniverses

def isos(n, imp):
    subs = sorted(subuniverses(n, imp), key=len)
    out = []
    for S in subs:
        for T in subs:
            if len(S) != len(T) or not S: continue
            Sl = sorted(S)
            for perm in itertools.permutations(sorted(T)):
                f = dict(zip(Sl, perm))
                if all(f[n - x] == n - f[x] for x in Sl) and \
                   all(f[imp(n, x, y)] == imp(n, f[x], f[y]) for x in Sl for y in Sl):
                    if S != T or any(f[x] != x for x in Sl):
                        out.append((tuple(Sl), tuple(f[x] for x in Sl)))
    return out

def disc_search(n, imp, cap=200_000):
    pts = list(itertools.product(range(n + 1), repeat=3))
    target = tuple(z if x == y else x for x, y, z in pts)
    gens = [tuple(p[i] for p in pts) for i in range(3)]
    S = set(gens); front = list(gens); lst = list(gens)
    while front and len(S) < cap:
        new = []
        for u in front:
            cands = [tuple(n - c for c in u)]
            for v in lst:
                cands.append(tuple(imp(n, a, b) for a, b in zip(u, v)))
                cands.append(tuple(imp(n, b, a) for a, b in zip(u, v)))
            for w in cands:
                if w not in S:
                    S.add(w); new.append(w); lst.append(w)
                    if w == target: return True, len(S)
        front = new
    return (target in S), len(S)

if __name__ == "__main__":
    for n in range(2, 11):
        a, b = isos(n, G), isos(n, E)
        print(f"n={n:2}: netrivijalni unutarnji izomorfizmi G: {a}  | isti kao ∅: {a == b}", flush=True)
    for n in (2, 3, 4):
        for name, imp in (("G", G), ("∅", E)):
            print(f"n={n} {name}: diskriminator term? {disc_search(n, imp)}", flush=True)
