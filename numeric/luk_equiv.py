import sys
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, interp, subuniverses
luk = lambda n, x, y: min(n, n - x + y)
for n in (4, 8, 16):
    print(f"n={n}: isti podsvemiri Ł i G: {subuniverses(n, luk) == subuniverses(n, G)};"
          f" →G iz Ł (K=2): {interp(n, luk, G, 2)}; →Ł iz G (K=2): {interp(n, G, luk, 2, samples=3000)}", flush=True)
