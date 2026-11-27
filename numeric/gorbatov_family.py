# Gorbatovljev graf proturječnosti za OBITELJ matrica: retci = n, stupci = normalizirane točke
# (x/n, y/n) ∈ ℚ², vrijednost = (x →ₙ y)/n.  Djelomična funkcija (redak n definiran samo na
# (1/n)ℤ²).  n1 — n2 brid ⇔ tablice se razlikuju na zajedničkoj točki.
# Kromatski broj = najmanji broj usklađenih podobitelji (svaka ima direktni limes).
import sys
from fractions import Fraction as F
from math import gcd
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, isprime
luk = lambda n, x, y: min(n, n - x + y)
def conflict(imp, n1, n2):
    g = gcd(n1, n2); s1, s2 = n1 // g, n2 // g
    for a in range(g + 1):
        for b in range(g + 1):
            if F(imp(n1, a*s1, b*s1), n1) != F(imp(n2, a*s2, b*s2), n2): return True
    return False
def graph(imp, ns):
    return {(a, b) for i, a in enumerate(ns) for b in ns[i+1:] if conflict(imp, a, b)}
def chromatic(ns, Ed):
    adj = {n: set() for n in ns}
    for a, b in Ed: adj[a].add(b); adj[b].add(a)
    order = sorted(ns, key=lambda v: -len(adj[v]))
    best = [len(ns) + 1]
    col = {}
    def bt(i, k):
        if k >= best[0]: return
        if i == len(order): best[0] = k; return
        v = order[i]; used = {col[u] for u in adj[v] if u in col}
        for c in range(k):
            if c not in used: col[v] = c; bt(i + 1, k); del col[v]
        col[v] = k; bt(i + 1, k + 1); del col[v]
    bt(0, 0)
    return best[0], adj
N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
ns = list(range(4, N + 1, 2))
for name, imp in (("Ł", luk), ("∅", E), ("G", G)):
    Ed = graph(imp, ns)
    chi, adj = chromatic(ns, Ed)
    print(f"{name}: parni n ∈ [4,{N}], bridova {len(Ed)}, kromatski broj {chi}")
    if name == "G":
        divs = all((a % b == 0 or b % a == 0) for a, b in Ed)
        print(f"   svi bridovi su parovi djeljivosti: {divs}")
        bad = [(a, b) for a, b in Ed if not (a % b == 0 or b % a == 0)][:10]
        print("   iznimke:", bad)
        # predviđanje: n1 | n2, n1 ima Goldbachov par x < n1-x  ⇒ brid
        pred = {(a, b) for a in ns for b in ns if a < b and b % a == 0 and
                any(isprime(x) and isprime(a - x) for x in range(2, a // 2) if x < a - x and x % 2 == (a - x) % 2)}
        print(f"   predviđeni bridovi = stvarni: {pred == Ed}; |pred − E| = {len(pred - Ed)}, |E − pred| = {len(Ed - pred)}")
