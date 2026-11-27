"""Sharpness conjecture for the barrier family M_n(P).

Key lemma: in M_n(P), 0 -> y = n and x -> n = n.  Hence if s(a) = n and u(b) = n for unary
terms s, u, then (~u -> s) equals n at a and at b.  By induction:
    M_n(P) has a tautology  <=>  for every v in {0..n}, n lies in Sg({v}).
So the problem reduces to n+1 closures in an (n+1)-element algebra.

Conjecture (n = 2^v m, m odd >= 3): tautology <=> for every e | m with m/e >= 3,
P marks a pair (x, n-x), x < n-x, with 2^v e | x.
"""
import sys, random, itertools


def imp(n, P, x, y):
    if 0 < x < y < n:
        if x + y < n: return x
        if x + y == n: return n if ((x - y) % 2 == 0 and (x, y) in P) else x
        return y
    if 0 < x == y < n and x + y != n: return y
    return n if x <= y else n - x + y


def table(n, P):
    return [[imp(n, P, x, y) for y in range(n + 1)] for x in range(n + 1)]


def sg(n, T, v):
    S = {v}; frontier = [v]
    while frontier:
        new = []
        for a in frontier:
            c = n - a
            if c not in S: S.add(c); new.append(c)
        cur = list(S)
        for a in frontier:
            for b in cur:
                for c in (T[a][b], T[b][a]):
                    if c not in S: S.add(c); new.append(c)
        frontier = new
    return S


def has_taut(n, P):
    T = table(n, P)
    return all(n in sg(n, T, v) for v in range(1, n))


def split(n):
    v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v, n


def conj(n, P):
    v, m = split(n)
    if m == 1: return True
    for e in range(1, m + 1):
        if m % e == 0 and m // e >= 3:
            d = 2 ** v * e
            if not any(x % d == 0 for (x, y) in P): return False
    return True


def pairs(n):
    return [(x, n - x) for x in range(1, (n + 1) // 2) if (n - 2 * x) % 2 == 0 and x < n - x]


if __name__ == "__main__":
    # the open test case
    print("n=34, P={(2,32)}: tautology =", has_taut(34, {(2, 32)}), " conjecture =", conj(34, {(2, 32)}))
    T = table(34, {(2, 32)})
    print("  Sg(v) without 34:", [v for v in range(1, 34) if 34 not in sg(34, T, v)])
    # sanity: Goldbach matrix (both prime) -> tautology iff power of 2
    isp = lambda k: k > 1 and all(k % d for d in range(2, int(k ** .5) + 1))
    bad = [n for n in range(3, 300) if has_taut(n, {p for p in pairs(n) if isp(p[0]) and isp(p[1])})
           != (split(n)[1] == 1)]
    print("Goldbach matrix, 3<=n<300, mismatches with 'n = 2^k':", bad)
    NEX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    NR = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    counter = []
    for n in range(3, NEX + 1):          # exhaustive over all P
        pr = pairs(n); cnt = 0
        for r in range(len(pr) + 1):
            for P in itertools.combinations(pr, r):
                P = set(P); cnt += 1
                if has_taut(n, P) != conj(n, P): counter.append((n, sorted(P)))
        print(f"n={n}: {cnt} predicates, counterexamples so far {len(counter)}", flush=True)
    random.seed(1)
    for n in range(NEX + 1, NR + 1):     # random P
        pr = pairs(n)
        for _ in range(300):
            P = {p for p in pr if random.random() < random.choice([0.05, 0.15, 0.4])}
            if has_taut(n, P) != conj(n, P): counter.append((n, sorted(P)))
    print("counterexamples:", counter[:20], "total", len(counter))
