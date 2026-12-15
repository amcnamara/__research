"""Two switched blocks and an arbitrary set of separately imported colours."""
from collections import Counter
from itertools import combinations,product
from random import Random

import networkx as nx

import twin_edge_copies_in_a_cubic_signed_colour_pin as old
from rainbow_matchings_in_the_compact_sat_source import (
    RainbowSource,printed_rows,buckets)
from check_unconditioned_three_occurrence_native_sources import transformed,literal_score
from lifting_the_three_colour_trials_to_every_signed_row import force


def enlarged(F):
    h = len(F[0])
    g = 2*h
    M = 6*g
    T = []
    for e in range(M):
        b,p = divmod(e,3*g)
        i,j = divmod(p,3)
        a = b*g+i
        dest = F[j][i] if i<h else h+(i-h+j)%h
        if p==0:
            dest = h
        if p==3*h:
            dest = F[0][0]
        y = e if e else 3*h
        tail = 0 if e==3*h-1 else (e+1)%M
        T.extend([(a,2*g+y,b*g+dest), (2*g+e,a,2*g+e),
                  (2*g+e,2*g+e,2*g+(e+3*g)%M),
                  (2*g+e,2*g+tail,2*g+(e+1)%M)])
    q = 8*g
    for i,j in combinations(range(3),2):
        assert len({(t[i],t[j]) for t in T})==len(T)
    assert all(Counter(t[j] for t in T)==Counter({i:3 for i in range(q)})
               for j in range(3))
    return T,12*h,0


def requested_index(M,key):
    return next(i for i,(c,(r,m)) in enumerate(zip(M.source.cores,M.local))
                if c.sites[r.bit_length()-1]==abs(key) and (m&r!=0)==(key<0))


def cuts(M,key):
    T = M.triples
    a = requested_index(M,key)
    for i in (0,1):
        for b,v in enumerate(T):
            if b==a or T[a][1-i]!=v[1-i]:
                continue
            G = nx.Graph()
            G.add_edges_from((t[i],~t[2]) for e,t in enumerate(T) if e not in (a,b))
            for S in nx.connected_components(G):
                U = {x for x in S if x>=0}
                W = {~y for y in S if y<0}
                if len(U)!=len(W):
                    continue
                A = {e for e,t in enumerate(T) if t[i] in U}
                B = {e for e,t in enumerate(T) if t[2] in W}
                if A^B=={a,b} and len(A-B)==1:
                    yield (len(W),i,b,U,W)


def screen(h,big,F=None):
    T,a,b = (enlarged if big else old.triples)(F if F else old.pattern(h))
    for seed in (37,38):
        C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
        key = K[3*a+1]
        M = RainbowSource(C)
        W = old.recover(C)
        assert W and not literal_score(C,W)
        padded = W|{len(W)+1:0,len(W)+2:1}
        assert not literal_score(force(C,-key),padded)
        assert literal_score(force(C,key),padded)==1
        sizes = sorted(r[0] for r in cuts(M,key))
        assert sizes==([h,h] if big else [3,h])
        print(h,big,seed,len(C)+4,key,sizes,flush=True)


def views(F,r):
    h = len(F[0])
    deleted = F[0][0]
    R = [sum(1<<v[i] for v in F if v[i]!=deleted) for i in range(h)]
    for k in range(1,r+1):
        for I in combinations(range(h),k):
            seen = single = bits = 0
            for i in I:
                single = (single & ~R[i]) | (R[i] & ~seen)
                seen |= R[i]
                bits |= 1<<i
            yield bits,seen,single

def duads():
    """The 15 pairs and 15 partitions into pairs of a six-element set."""
    A = list(map(frozenset,combinations(range(6),2)))
    R = [C for C in combinations(range(15),3) if len(set.union(
        *(set(A[i]) for i in C)))==6]
    G = nx.Graph()
    G.add_edges_from((i,~j) for j,row in enumerate(R) for i in row)
    F = []
    for j in range(3):
        M = nx.bipartite.maximum_matching(G,top_nodes=range(15))
        F.append([~M[i] for i in range(15)])
        G.remove_edges_from((i,M[i]) for i in range(15))
    return F


def numset(mask):
    return {j for j in range(mask.bit_length()) if mask>>j&1}


def restriction(F,Y,W,r):
    """Finite check for the 15-point graph, nu=1/4, delta=4/3."""
    h = len(F[0])
    d = F[0][0]
    S,N,_ = max(((i,s,a) for i,s,a in Y if 4*(a&~W).bit_count()<i.bit_count()),
               key=lambda row:row[0].bit_count(),default=(0,0,0))
    assert 13*S.bit_count()<=12*W.bit_count()
    # Direct maximization is a small-control search only. Match every
    # hole and, among such matchings, cover all members of S.
    G = nx.Graph()
    G.add_weighted_edges_from((i,~f[i],int((S>>i)&1))
                              for i in range(h) for f in F if f[i]!=d)
    L = nx.max_weight_matching(G,maxcardinality=True)
    support = {(i,~j) if i>=0 else (j,~i) for i,j in L}
    assert len(support)==h-1 and numset(S)<={i for i,j in support}
    T = {i:j for i,j in support if S>>i&1 or W>>j&1}
    U = sum(1<<j for j in T.values())
    V = sum(1<<i for i in T)
    assert W&~U==0 and U&~(W|N)==0
    assert h-len(T)==(h-1-U.bit_count())+1
    for i,s,a in Y:
        if not i&V and i.bit_count()<=r-S.bit_count():
            assert 4*(a&~U).bit_count()>=i.bit_count()
    return S,T


def project(F,R,vacancy):
    """Two tied copies. In the second block skip the indicated colour."""
    h = len(F[0])
    deleted = F[0][0]
    oldholes = set(R.values())
    A,var = {},{}
    for e in range(12*h):
        i,j = divmod(e%(6*h),3)
        if i<h:
            y = F[j][i]
            if i in R:
                v = 1 if y==R[i] else -1
            elif y in oldholes or y==deleted:
                v = -1
            else:
                v = 2+3*i+j
                var[v] = i,y
        else:
            step = int(0<vacancy<=i-h)
            v = 1 if j==step else -1
        for k,x in enumerate((v,v,-v,-1)):
            A[4*e+k] = x
    return A,var


def validate(T,A,var,W,v):
    """Check every granted row via a local source pivot, including totality."""
    h = len(T)//48
    census = Counter()
    for k in range(3):
        for z,row in buckets(T,range(len(T)),k).items():
            f = [A[j] for j in row if A[j]!=-1]
            must = k<2 or z>=4*h or (z%(2*h)<h and W>>(z%(2*h))&1)
            if 1 in f:
                assert f==[1]
                census['constant'] += 1
            elif len(f)==2 and f[0]==-f[1]:
                census['opposite'] += 1
            elif k<2:
                i, = {var[j][0] for j in f}
                assert sorted(f)==sorted(a for a,p in var.items() if p[0]==i)
                census['pigeon'] += 1
            elif f:
                assert not must
                assert len(f)==len(set(f)) and min(f)>=2
                assert {var[j][1] for j in f}=={z%(2*h)}
                census['hole'] += 1
            else:
                assert not must and z%(2*h)==h+v
                census['vacancy'] += 1
    assert census['vacancy']==2
    return census


def exercise():
    F = duads()
    T,a,b = enlarged(F)
    h = len(F[0])
    Y = list(views(F,3))
    assert [min(w.bit_count() for i,s,w in Y if i.bit_count()==j)
            for j in (1,2,3)]==[2,3,4]
    assert len(Y)==575
    files = []
    for seed in (37,38):
        C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
        files.append((force(C,K[3*a+1]),K))
    # Taking the preimages under the first permutation alone can isolate
    # a live pigeon when both its other neighbours were requested.
    bad = sum(1<<f[0] for f in F[1:])
    naive = {i for i,z in enumerate(F[0]) if bad>>z&1}
    assert 0 not in naive
    assert {f[0] for f in F}=={F[0][0]}|{F[0][i] for i in naive}
    counts = Counter()
    checks = 0
    for k in range(4):
        for J in combinations(set(range(h))-{F[0][0]},k):
            W = sum(1<<j for j in J)
            S,R = restriction(F,Y,W,3)
            if W==bad:
                assert 0 in R and R[0] in J
                print('two-neighbour failure',J,sorted(naive),sorted(R.items()),flush=True)
            counts[k,S.bit_count(),len(R)] += 1
            # Of the first four destinations one has no requested copy.
            # Verify every possible skip, including both extreme positions.
            for v in sorted({0,1,2,3,h-1}):
                A,var = project(F,R,v)
                assert A[a]==1 and A[b]==-1
                census = validate(T,A,var,W,v)
                assert census['pigeon']==4*(h-len(R))
                # Different vacancies only affect the cyclic block. Check
                # both signed files at least once for every depleted W.
                if v!=k:
                    continue
                for C,K in files:
                    P = old.translate(A,K)
                    P[len(K)+1] = P[len(K)+2] = -1
                    scope = old.check_source(C,P,var)
                    assert scope['pigeon']==4*(h-len(R))
                    assert sum(scope.values())==3604
                    checks += len(C)
    assert sum(counts.values())==470
    print('size, closure, matched',sorted(counts.items()),checks,flush=True)


if __name__=='__main__':
    for h,large in product((5,15,30),(False,True)):
        screen(h,large,duads() if h==15 else None)
    exercise()
