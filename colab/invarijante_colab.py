# === Colab: invarijante klona Mₙ(P) (podsvemiri od M^k generirani jednom k-torkom) ===
# Samostalno, bez ovisnosti. U Colabu: zalijepiti u ćeliju i pokrenuti (ili !python ovo.py N1 N2 K).
# Za svaku k-torku t (k = 2 ili 3) računa R = Sg(t) ⊆ M^k i uspoređuje s onim što određuju
# projekcije nižeg reda (k=2: Sg(a)×Sg(b); k=3: sve binarne projekcije). Ispisuje odstupanja.
# Kontrola: za Łukasiewicza (quasi-primal) ne smije biti odstupanja.
import sys, time, itertools

def isprime(k): return k > 1 and all(k % d for d in range(2, int(k**0.5) + 1))

def imp_luk(n, x, y): return min(n, n - x + y)

def imp_P(P):
    def f(n, x, y):
        if 0 < x < y < n:
            if x + y < n: return x
            if x + y == n: return n if (x % 2 == y % 2 and P(x, y)) else x
            return y
        if 0 < x == y < n and x + y != n: return y
        return n if x <= y else n - x + y
    return f

GOLD = imp_P(lambda a, b: isprime(a) and isprime(b))

def sg(n, imp, t):
    """semi-naivno zatvorenje k-torke pod ~ i → (po koordinatama)"""
    S = {t}; front = [t]
    while front:
        new = []
        def add(u):
            if u not in S: S.add(u); new.append(u)
        for x in front:
            add(tuple(n - c for c in x))
            for y in list(S):
                add(tuple(imp(n, a, b) for a, b in zip(x, y)))
                add(tuple(imp(n, b, a) for a, b in zip(x, y)))
        front = new
    return frozenset(S)

def run(n, imp, k, name):
    one = {a: {u[0] for u in sg(n, imp, (a,))} for a in range(n + 1)}
    two = {}
    hits = []
    for a in range(n + 1):
        for b in range(n + 1):
            if a == b: continue
            R = sg(n, imp, (a, b)); two[(a, b)] = R
            if k == 2 and a < b and len(R) != len(one[a]) * len(one[b]):
                hits.append(((a, b), sorted(R)))
    if k == 3:
        for t in itertools.combinations(range(n + 1), 3):
            R = sg(n, imp, t)
            a, b, c = t
            bound = sum(1 for x in one[a] for y in one[b] if (x, y) in two[(a, b)]
                        for z in one[c] if (x, z) in two[(a, c)] and (y, z) in two[(b, c)])
            if len(R) != bound:
                hits.append((t, len(R), bound))
    print(f"{name:5} n={n:3} k={k}: {len(hits)} odstupanja", flush=True)
    for h in hits[:10]: print("     ", h)
    return hits

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a.isdigit() or a == "gold"]   # Colab dodaje -f <put>
    N1, N2, K = (int(args[0]), int(args[1]), int(args[2])) if len(args) >= 3 else (3, 10, 3)
    ONLY_GOLD = "gold" in args   # Łukasiewicz je samo kontrola (poznato: quasi-primalan)
    t0 = time.time()
    for n in range(N1, N2 + 1):
        if not ONLY_GOLD: run(n, imp_luk, K, "Luk")
        run(n, GOLD, K, "Gold")
        print(f"      [{time.time() - t0:.0f} s]", flush=True)
