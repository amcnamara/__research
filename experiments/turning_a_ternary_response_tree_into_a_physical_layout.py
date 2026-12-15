"""Change the layout, keeping the same physical graph.

T is a binary tuple tree, one leaf per cell. Each arc is (source,target,sign)
in local frames. The sign is 1 or 2. Parallel and loop arcs retain indices.
"""

from collections import Counter
from random import Random

from comparing_signed_macro_cuts_to_ternary_responses import formula


def restrict(T,S):
    if type(T)==int:
        return T if T in S else None
    a,b=(restrict(t,S) for t in T)
    return b if a is None else a if b is None else (a,b)


def labels(T,relab):
    return relab[T] if type(T)==int else tuple(labels(t,relab) for t in T)


def replace(T,v,P):
    return P if T==v else T if type(T)==int else tuple(replace(t,v,P) for t in T)


def reroot(T,v):
    # Along the route from root to v, accumulate off-path trees from the top.
    def walk(t,rest):
        if type(t)==int:
            return None if t!=v else v if rest is None else (v,rest)
        for p,q in (t,t[::-1]):
            a=walk(p,q if rest is None else (rest,q))
            if a is not None:
                return a
    return walk(T,None)


def reachable(E,n,i,start=None):
    g=[[] for _ in range(n)]
    for j,(u,v,a) in enumerate(E):
        if i!=j:
            g[u].append((v,a))
    order=[E[i][0] if start is None else start]
    sign={order[0]:1}
    for v in order:
        for u,a in g[v]:
            if u not in sign:
                order.append(u)
                sign[u]=a*sign[v]%3
    return sign


def merge4(E,T):
    # One tree per induced connected component.
    if type(T)==int:
        return [({T},T)]
    pieces=sum((merge4(E,t) for t in T),[])
    owner={v:i for i,(S,_) in enumerate(pieces) for v in S}
    N=list(range(len(pieces)))
    total=[0]*len(N)
    bonds=Counter()
    adj=[set() for _ in N]
    for u,v,_ in E:
        i,j=owner.get(u),owner.get(v)
        if i==j:
            continue
        if i is not None:
            total[i]+=1
        if j is not None:
            total[j]+=1
        if i is not None and j is not None:
            adj[i].add(j)
            adj[j].add(i)
            bonds[min(i,j),max(i,j)]+=1
    assert min(total)>=4
    pairs=[set() for _ in N]
    for (i,j),m in bonds.items():
        if m>=2 and total[i]==total[j]==4:
            pairs[i].add(j)
            pairs[j].add(i)
    assert max(map(len,pairs))<=2
    out=[]
    while N:
        order=[N.pop()]
        for i in order:
            for j in adj[i]:
                if j in N:
                    order.append(j)
                    N.remove(j)
        # Within the new component, traverse path and cycle bundles in order.
        pool=set(order)
        R=None
        X=set()
        while pool:
            i=min(pool,key=lambda j:(len(pairs[j]),j))
            while True:
                pool.remove(i)
                V,A=pieces[i]
                R=(R,A) if R is not None else A
                X.update(V)
                J=pairs[i]&pool
                if not J:
                    break
                i=min(J)
        out.append((X,R))
    return out


def widths(E,T):
    masks=[]
    def walk(t):
        if type(t)==int:
            S=1<<t
        else:
            p,q=map(walk,t)
            assert not p&q
            S=p|q
        masks.append(S)
        return S
    assert walk(T)==(1<<(len(E)//2))-1
    g,w=zip(*(formula(E,S) for S in masks))
    return max(g),max(w)


def convert(E,T,stats):
    n=len(E)//2
    old,width=widths(E,T)
    def side(i,U):
        # Keep U and shortcut a directed trail through the other side.
        (u,v,a)=E[i]
        [(x,y,b)]=[(x,y,b) for x,y,b in E if x not in U and y in U]
        V=sorted(U)
        rho={j:k for k,j in enumerate(V)}
        dest=reachable([(u,v,a) for u,v,a in E if u not in U and v not in U],n,-1,start=v)
        F=[(rho[u],rho[v],a) for u,v,a in E if u in U and v in U]
        F.append((rho[u],rho[y],a*b*dest[x]%3))
        Q=labels(restrict(T,U),rho)
        assert widths(F,Q)[1]<=width
        R=convert(F,Q,stats)
        return u,labels(R,V)
    for i in range(2*n):
        S=set(reachable(E,n,i))
        if len(S)<n:
            stats[0]+=1
            V=set(range(n))-S
            u,A=side(i,S)
            [j]=[j for j,(x,y,_) in enumerate(E) if x in V and y in S]
            v,B=side(j,V)
            R=replace(A,u,(u,reroot(B,v)))
            break
    else:
        stats[1]+=1
        [(_,R)]=merge4(E,T)
    g,_=widths(E,R)
    assert g<=20*width+28
    return R


def tree(N):
    return N[0] if len(N)==1 else (tree(N[::2]),tree(N[1::2]))


def run():
    rng=Random(693)
    stats=[0,0]
    peak=0
    for n in range(2,21):
        for _ in range(16):
            p=list(range(n))
            rng.shuffle(p)
            E=[(i,j,rng.choice((1,2))) for i in range(n) for j in ((i+1)%n,p[i])]
            rng.shuffle(p)
            T=tree(p)
            R=convert(E,T,stats)
            peak=max(peak,widths(E,R)[0])
    print("random layouts",stats,peak)
    for n in (8,32,128):
        E=[(i,(i+1)%n,a) for i in range(n) for a in (1,2)]
        # Order each parity class consecutively, then join the two classes.
        def path(L):
            R=L[0]
            for i in L[1:]:
                R=(R,i)
            return R
        T=(path(range(0,n,2)),path(range(1,n,2)))
        old=widths(E,T)
        R=convert(E,T,[0,0])
        new=widths(E,R)
        print("doubled",n,old,new)
        assert old==(2*n,2) and new[0]==4


if __name__=="__main__":
    run()
