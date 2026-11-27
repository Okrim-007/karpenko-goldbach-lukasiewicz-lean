"""Unakrsna provjera lokalnog kriterija (Lean Barrier.taut_iff_local):
tautologija u M_n(P)  <=>  za svaki prosti p | n skup D siječe podgrupu reda p (višekratnici n/p).
Izravno: tautologija <=> za svaki v, n je u Sg({v}) (lema o jednom generatoru)."""
import random
def imp(n,x,y,M):
    if 0<x<y<n:
        if x+y<n: return x
        if x+y==n: return n if (x%2==y%2 and x in M) else x
        return y
    if 0<x==y<n and x+y!=n: return y
    return n if x<=y else n-x+y
def taut_direct(n,M):
    for v in range(n+1):
        S={v}; frontier=[v]
        while frontier:
            new=[]
            for a in frontier:
                for b in [n-a]+[imp(n,a,c,M) for c in S]+[imp(n,c,a,M) for c in S]:
                    if b not in S: S.add(b); new.append(b)
            frontier=new
        if n not in S: return False
    return True
def primes_div(n): return [p for p in range(2,n+1) if n%p==0 and all(p%q for q in range(2,p))]
def taut_local(n,M):
    D={x for x in range(1,n) if 2*x==n or (min(x,n-x) in M and x%2==(n-x)%2 and 2*x!=n)}
    return all(any(x%(n//p)==0 for x in D) for p in primes_div(n))
random.seed(1); bad=0; tot=0
for n in range(1,61):
    for _ in range(200):
        M={x for x in range(1,(n+1)//2) if 2*x<n and random.random()<random.choice([0.05,0.2,0.5])}
        tot+=1
        if taut_direct(n,M)!=taut_local(n,M): bad+=1; print("neslaganje",n,sorted(M))
print("slučajeva:",tot,"neslaganja:",bad)
