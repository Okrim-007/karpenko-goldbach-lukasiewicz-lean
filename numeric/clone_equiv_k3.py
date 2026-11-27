import sys, random
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, interp
for n in (8, 10, 12, 14, 16):
    r1 = interp(n, E, G, 3, samples=300, rng=random.Random(n))
    r2 = interp(n, G, E, 3, samples=300, rng=random.Random(n + 1))
    print(f"n={n:2} K=3 (uzorak): G iz ∅ {r1};  ∅ iz G {r2}", flush=True)
