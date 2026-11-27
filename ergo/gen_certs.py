"""Generate straight-line-program certificates: for every triple g in {0..n}^3 a unary
term t (in ~ and ->G) with t(g) = (n,n,n) coordinatewise.  Output: ErgoAI facts."""
import sys, itertools
sys.path.insert(0, '')
def isprime(k): return k>1 and all(k%d for d in range(2,int(k**.5)+1))
def A(n,x,y):
    if 0<x<y<n and x+y<n: return x
    if 0<x<y<n and x+y==n: return n if ((x-y)%2==0 and isprime(x) and isprime(y)) else x
    if 0<x<y<n and x+y>n: return y
    if 0<x==y<n and x+y!=n: return y
    return n if x<=y else n-x+y
n=int(sys.argv[1]); out=sys.argv[2]
T=[[A(n,x,y) for y in range(n+1)] for x in range(n+1)]
D=(n,)*3
def cert(g):
    par={g:('x',)}; fr=[g]
    if g==D: return par
    while fr:
        new=[]
        for u in fr:
            v=tuple(n-c for c in u)
            if v not in par:
                par[v]=('neg',u); new.append(v)
                if v==D: return par
        cur=list(par)
        for u in fr:
            for w in cur:
                for a,b in ((u,w),(w,u)):
                    z=tuple(T[a[i]][b[i]] for i in range(3))
                    if z not in par:
                        par[z]=('imp',a,b); new.append(z)
                        if z==D: return par
        fr=new
    return None
def program(par):
    order=[]; idx={}
    def visit(u):
        if u in idx: return
        p=par[u]
        for c in p[1:]: visit(c)
        idx[u]=len(order); order.append((u,p))
    visit(D)
    return [(k, p[0], [idx[c] for c in p[1:]]) for k,(u,p) in enumerate(order)]
lines=[f"/* certificates for n = {n}: every triple reaches ({n},{n},{n}) */", f"certN({n})."]
maxlen=0; gid=0; fail=[]
for g in itertools.product(range(n+1),repeat=3):
    par=cert(g)
    if par is None: fail.append(g); continue
    prog=program(par); maxlen=max(maxlen,len(prog))
    lines.append(f"gen({gid},{g[0]},{g[1]},{g[2]}).")
    for k,op,args in prog:
        lines.append(f"step({gid},{k},{'x' if op=='x' else op+'('+','.join(map(str,args))+')'}).")
    lines.append(f"final({gid},{len(prog)-1}).")
    gid+=1
open(out,'w').write('\n'.join(lines)+'\n')
print("generators",gid,"failures",fail[:5],len(fail),"max program length",maxlen)
