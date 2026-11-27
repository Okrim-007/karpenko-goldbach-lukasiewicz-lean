"""Karpenko (2006) §VII.3: matrica M^e_{n+1} = M_n(P) s P = 'isti paritet'.
Provjera Thm 5: za paran n izraz (Ee) daje Lukasiewiczevu implikaciju."""
import sys

def make(n):
    neg = lambda x: n - x
    def ie(x, y):
        if 0 < x < y < n:
            if x + y < n: return x
            if x + y == n: return x if (x % 2 != y % 2) else n
            return y
        if 0 < x == y < n and x + y != n: return y
        return n if x <= y else n - x + y
    luk = lambda x, y: min(n, n - x + y)
    i1 = lambda x, y: ie(neg(ie(ie(y, x), neg(ie(y, x)))), ie(x, y))
    i2 = lambda x, y: ie(neg(ie(ie(y, x), neg(ie(y, x)))), i1(neg(y), neg(x)))
    o1 = lambda x, y: i2(i2(x, y), y)
    i3 = lambda x, y: ie(neg(ie(ie(neg(x), neg(x)), neg(ie(x, x)))), y)
    i4 = lambda x, y: o1(i3(ie(x, y), ie(neg(y), neg(x))), i3(ie(neg(y), neg(x)), ie(x, y)))
    return luk, i1, i2, i4

for n in range(4, int(sys.argv[1]) if len(sys.argv) > 1 else 41, 2):
    luk, i1, i2, i4 = make(n)
    bad = [(x, y, i4(x, y), luk(x, y)) for x in range(n + 1) for y in range(n + 1) if i4(x, y) != luk(x, y)]
    print(f"n={n:2d}: (Ee) = Luk-> ? {not bad}   odstupanja={len(bad)}  primjer={bad[:2]}")
