# Nužan uvjet kvaziprimalnosti: ternarni diskriminator t(x,y,z) = z ako x=y, inače x,
# lokalno interpoliran na K=2 točke: (t(p), t(q)) ∈ Sg_{A²}((p1,q1),(p2,q2),(p3,q3)).
import sys, itertools, random
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, sg
def luk(n, x, y): return min(n, n - x + y)
t = lambda x, y, z: z if x == y else x
cache = {}
def check(n, imp, name, samples):
    rng = random.Random(n); pts = list(itertools.product(range(n + 1), repeat=3)); bad = 0
    for _ in range(samples):
        p, q = rng.choice(pts), rng.choice(pts)
        gens = frozenset((p[i], q[i]) for i in range(3))
        key = (name, n, gens)
        if key not in cache: cache[key] = sg(n, imp, list(gens))
        if (t(*p), t(*q)) not in cache[key]: bad += 1
    print(f"{name:4} n={n:2}: {samples} parova, neuspjeha {bad}", flush=True)
if __name__ == "__main__":
  for n in (2, 3, 4, 5, 6, 8, 10):
    for name, imp in (("Luk", luk), ("G", G), ("∅", E)):
        check(n, imp, name, 4000)
