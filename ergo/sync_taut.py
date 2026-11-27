"""Search a tautology of the natural Goldbach-Karpenko matrix as a synchronizing word:
letters = unary term functions of depth <= D (with their terms), BFS over image sets."""
import sys, time
def isprime(k): return k>1 and all(k%d for d in range(2,int(k**.5)+1))
def A(n,x,y):
    if 0<x<y<n and x+y<n: return x
    if 0<x<y<n and x+y==n: return n if ((x-y)%2==0 and isprime(x) and isprime(y)) else x
    if 0<x<y<n and x+y>n: return y
    if 0<x==y<n and x+y!=n: return y
    return n if x<=y else n-x+y
n=int(sys.argv[1]); D=int(sys.argv[2]) if len(sys.argv)>2 else 3
V=range(n+1); T=[[A(n,x,y) for y in V] for x in V]
ident=tuple(V); term={ident:'x'}; fr=[ident]
for level in range(D):
    new=[]
    for f in fr:
        g=tuple(n-v for v in f)
        if g not in term: term[g]='~'+term[f]; new.append(g)
    cur=list(term)
    for f in fr:
        for g in cur:
            for a,b in ((f,g),(g,f)):
                h=tuple(T[a[i]][b[i]] for i in V)
                if h not in term: term[h]='('+term[a]+' > '+term[b]+')'; new.append(h)
    fr=new
letters=list(term)
print("letters:",len(letters),flush=True)
start=frozenset(V); goal=frozenset([n])
prev={start:None}; q=[start]; t0=time.time()
while q and goal not in prev:
    nq=[]
    for s in q:
        for f in letters:
            img=frozenset(f[v] for v in s)
            if img not in prev:
                prev[img]=(s,f); nq.append(img)
                if img==goal: break
        if goal in prev: break
    q=nq
    print("subsets:",len(prev),"time",round(time.time()-t0,1),flush=True)
if goal in prev:
    word=[]; s=goal
    while prev[s]: s,f=prev[s]; word.append(f)
    word.reverse()                      # apply word[0] first
    t='x'
    for f in word: t=term[f].replace('x','('+t+')') if t!='x' else term[f]
    # verify
    ok=all(eval_ok for eval_ok in [True])
    vals=list(V)
    for f in word: vals=[f[v] for v in vals]
    print("TAUTOLOGY: word length",len(word),"values",set(vals))
    print("letters used:",[term[f] for f in word])
else:
    print("no synchronizing word with these letters")
