import sys, itertools, random
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, sg, subuniverses
t = lambda x, y, z: z if x == y else x
for n in (3, 5, 6, 10):
    pts = list(itertools.product(range(n + 1), repeat=3)); rng = random.Random(n); shown = 0
    print(f"n={n}: podsvemiri {sorted(map(sorted, subuniverses(n, E)), key=len)}")
    seen = set()
    for _ in range(20000):
        p, q = rng.choice(pts), rng.choice(pts)
        gens = sorted({(p[i], q[i]) for i in range(3)})
        R = sg(n, E, gens)
        if (t(*p), t(*q)) not in R:
            key = frozenset(R)
            if key in seen: continue
            seen.add(key)
            print(f"   p={p} q={q} t=({t(*p)},{t(*q)})  R={sorted(R)}")
            shown += 1
            if shown >= 3: break
