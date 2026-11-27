# Sklapa diskriminator kao formulu (stablo) u varijablama 0,1,2 i provjerava ga na svim trojkama.
import sys, itertools
sys.stdout.reconfigure(encoding="utf-8")
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from clone_equiv import G
from disc_construct import unary_clone

def V(i): return ("v", i)
def N(a): return ("n", a)
def I(a, b): return ("i", a, b)
def ev(n, imp, f, r):
    if f[0] == "v": return r[f[1]]
    if f[0] == "n": return n - ev(n, imp, f[1], r)
    return imp(n, ev(n, imp, f[1], r), ev(n, imp, f[2], r))
def subst(S, v, x):           # unarni term iz BFS-zapisa, s varijablom zamijenjenom formulom x
    how = S[v]
    if how[0] == "x": return x
    if how[0] == "~": return N(subst(S, how[1], x))
    return I(subst(S, how[1], x), subst(S, how[2], x))
def m(u, w): return N(I(u, N(w)))
def OR(u, w): return N(m(N(u), N(w)))
def size(f): return 1 if f[0] == "v" else 1 + sum(size(g) for g in f[1:])
def lean(f):
    if f[0] == "v": return f"(.var {f[1]})"
    if f[0] == "n": return f"(.neg {lean(f[1])})"
    return f"(.imp {lean(f[1])} {lean(f[2])})"

n = int(sys.argv[1]) if len(sys.argv) > 1 else 4
chis = [tuple(n if u == a else 0 for u in range(n + 1)) for a in range(n + 1)]
S = unary_clone(n, G, want=chis)
chi = None
for a in range(n + 1):
    term = m(subst(S, chis[a], V(0)), subst(S, chis[a], V(1)))
    chi = term if chi is None else OR(chi, term)
disc = m(I(chi, V(2)), I(N(chi), V(0)))
ok = all(ev(n, G, disc, r) == (r[2] if r[0] == r[1] else r[0])
         for r in itertools.product(range(n + 1), repeat=3))
print(f"n={n}: diskriminator ispravan na svih {(n+1)**3} trojki: {ok}; veličina formule {size(disc)}")
open(__import__("os").path.dirname(__import__("os").path.abspath(__file__)) + f"/disc_n{n}.lean.txt", "w").write(lean(disc))
