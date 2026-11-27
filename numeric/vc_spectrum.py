import cmath
def isprime(k): return k>1 and all(k%d for d in range(2,int(k**.5)+1))
def imp(n,x,y,P):
    if 0<x<y<n:
        if x+y<n: return x
        if x+y==n: return n if (x%2==y%2 and P(x,y)) else x
        return y
    if 0<x==y<n and x+y!=n: return y
    return n if x<=y else n-x+y
G=lambda a,b: isprime(a) and isprime(b); E=lambda a,b: False
bad=0
for n in range(4,41,2):
    k=n+1; w=cmath.exp(-2j*cmath.pi/k)
    D=[[imp(n,x,y,G)-imp(n,x,y,E) for y in range(k)] for x in range(k)]
    h=[D[x][(n-x)%k] for x in range(k)]
    H=[sum(h[x]*w**(u*x) for x in range(k)) for u in range(k)]
    for u in range(k):
        for v in range(k):
            F=sum(D[x][y]*w**(u*x+v*y) for x in range(k) for y in range(k))
            if abs(F-w**(v*n)*H[(u-v)%k])>1e-6: bad+=1
    if n in (10,20,30,40):
        print(n,"F(0,0) =",sum(map(sum,D)),"= sum(n-x), x<n/2 Goldbach:",sum(n-x for x in range(1,n//2) if G(x,n-x)))
print("mismatches:",bad)
