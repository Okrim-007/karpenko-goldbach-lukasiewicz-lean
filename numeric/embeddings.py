"""Ulaganja M_n(P) -> M_m(P) (homomorfizmi za ~ i ->, injektivni). Tocka 4: direktni limes.
Rezultat: za Goldbachov P nema nijednog ulaganja (8 <= n < m); za E i bez parova sva su skaliranja x -> (m/n) x."""
def isp(k): return k>1 and all(k%d for d in range(2,int(k**.5)+1))
def imp(n,x,y,P):
    if 0<x<y<n:
        if x+y<n: return x
        if x+y==n: return n if (x%2==y%2 and P(x,y)) else x
        return y
    if 0<x==y<n and x+y!=n: return y
    return n if x<=y else n-x+y
G=lambda a,b: isp(a) and isp(b)
E=lambda a,b: True
N=lambda a,b: False
def homs(n,m,P):
    # all maps f:{0..n}->{0..m} preserving ~ and ->, found by closure from f(1)=w
    out=[]
    for w in range(m+1):
        f={1:w}; ok=True; changed=True
        while changed and ok:
            changed=False
            items=list(f.items())
            for x,fx in items:
                for (a,b) in [(n-x,m-fx)]:
                    if a in f and f[a]!=b: ok=False
                    elif a not in f: f[a]=b; changed=True
                for y,fy in items:
                    a=imp(n,x,y,P); b=imp(m,fx,fy,P)
                    if a in f and f[a]!=b: ok=False
                    elif a not in f: f[a]=b; changed=True
        if ok and len(f)==n+1:
            if len(set(f.values()))==n+1: out.append(w)
    return out
for name,P in [("G",G),("E (svi parovi)",E),("bez parova",N)]:
    found=[]
    for n in range(8,41,2):
        for m in range(n+2,121,2):
            h=homs(n,m,P)
            if h: found.append((n,m,h))
    print(name, "ulaganja M_n -> M_m (8<=n<=40, n<m<=120):", len(found))
    print("  primjeri:", found[:6])
    print("  sva su skaliranja (m = w*n):", all(len(h)==1 and h[0]*n==m for n,m,h in found))
    print("  parovi (n,m) s n|m:", sum(1 for n in range(8,41,2) for m in range(n+2,121,2) if m%n==0))
