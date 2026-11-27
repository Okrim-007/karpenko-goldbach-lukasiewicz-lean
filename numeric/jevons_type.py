# Gorbatov gl. 7 prenesen: "tip" skupa označenih točaka D_n ⊆ ℤ/n pod Aut(ℤ/n) = (ℤ/n)^×.
# Vektor obilježja P_H: razdioba gcd(x − y, n) po parovima x ≠ y iz S_n (Goldbachove točke),
# invarijantan na x ↦ u·x.  Usporedba: slučajni podskupovi jedinica iste veličine.
import sys, random
from math import gcd
sys.stdout.reconfigure(encoding="utf-8")
def isprime(k): return k > 1 and all(k % d for d in range(2, int(k**0.5) + 1))
def gold(n): return [x for x in range(1, n) if x != n - x and isprime(x) and isprime(n - x)]
def PH(S, n):
    divs = [d for d in range(1, n + 1) if n % d == 0]
    c = {d: 0 for d in divs}
    for i, x in enumerate(S):
        for y in S[i+1:]: c[gcd(abs(x - y), n)] += 1
    return c
rng = random.Random(0)
for n in (60, 64, 90, 96, 210):
    S = gold(n); U = [x for x in range(1, n) if gcd(x, n) == 1]
    ph = PH(S, n)
    rnd = [PH(rng.sample(U, len(S)), n) for _ in range(300)]
    avg = {d: sum(r[d] for r in rnd) / len(rnd) for d in ph}
    print(f"n={n}: |S_n| = {len(S)} (r(n) = {len(S)//2}), |jedinice| = {len(U)}")
    print("   d | n :", " ".join(f"{d:>4}" for d in ph if ph[d] or avg[d] > 0.5))
    print("   Goldb.:", " ".join(f"{ph[d]:>4}" for d in ph if ph[d] or avg[d] > 0.5))
    print("   slučaj:", " ".join(f"{avg[d]:>4.0f}" for d in ph if ph[d] or avg[d] > 0.5))
