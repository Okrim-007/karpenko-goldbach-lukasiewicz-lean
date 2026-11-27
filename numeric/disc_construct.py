# Svođenje: m(u,w) = ~(u → ~w) zadovoljava m(n,w)=w, m(u,n)=u (provjera dolje), pa je
#   t(x,y,z) = m(c → z, ~c → x),  c = χ(x,y) ∈ {0,n} (n ako x = y)
# diskriminator. χ(x,y) = OR_a AND(χ_a(x), χ_a(y)) s AND = m, OR = De Morgan, ako su
# χ_a(u) = [u = a]·n unarni termi. Ovdje: unarni klon T1 (BFS po vektorima duljine n+1).
import sys, itertools
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G, E, imp_P

def check_m(n, imp):
    m = lambda u, w: n - imp(n, u, n - w)
    return all(m(n, w) == w and m(w, n) == w for w in range(n + 1))

def unary_clone(n, imp, cap=5_000_000, want=None):
    ident = tuple(range(n + 1))
    S = {ident: ("x",)}; order = [ident]; i = 0
    targets = set(want or [])
    while i < len(order) and len(S) < cap:
        u = order[i]; i += 1
        cand = [(tuple(n - c for c in u), ("~", u))]
        for w in order[:i]:
            cand.append((tuple(imp(n, a, b) for a, b in zip(u, w)), ("→", u, w)))
            cand.append((tuple(imp(n, b, a) for a, b in zip(u, w)), ("→", w, u)))
        for v, how in cand:
            if v not in S:
                S[v] = how; order.append(v)
        if targets and targets <= S.keys(): break
    return S

def show(S, v, depth=0):
    how = S[v]
    if how[0] == "x": return "x"
    if how[0] == "~": return "~" + show(S, how[1])
    return "(" + show(S, how[1]) + " → " + show(S, how[2]) + ")"

if __name__ == "__main__":
    for n in [int(a) for a in sys.argv[1:]] or [4]:
        imp = G
        print(f"n={n}: m ima svojstva jedinice: {check_m(n, imp)}")
        chis = [tuple(n if u == a else 0 for u in range(n + 1)) for a in range(n + 1)]
        S = unary_clone(n, imp, want=chis)
        print(f"  |T1| (ili dosegnuto) = {len(S)}")
        for a, c in enumerate(chis):
            print(f"  χ_{a}: {'DA  ' + show(S, c) if c in S else 'NE'}", flush=True)
