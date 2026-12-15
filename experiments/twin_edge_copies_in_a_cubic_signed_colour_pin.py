"""A degree-two native choice whose fifteen-clause lift needs growing degree."""
from collections import Counter
from itertools import combinations
from random import Random

from lifting_the_three_colour_trials_to_every_signed_row import force
import networkx as nx

from rainbow_matchings_in_the_compact_sat_source import (
    RainbowSource,printed_rows,buckets)
from check_unconditioned_three_occurrence_native_sources import transformed,literal_score


def pattern(h):
    R = Random(6181+h)
    while True:
        F = [R.sample(range(h),h) for _ in range(3)]
        if all(len({f[i] for f in F})==3 for i in range(h)):
            return F


def triples(F):
    h = len(F[0])
    g = h+3
    M = 6*g
    T = []
    for e in range(M):
        b,p = divmod(e,3*g)
        i,j = divmod(p,3)
        a = b*g+i
        dest = F[j][i] if i<h else h+(i-h+j)%3
        y = e
        if e==0:
            dest,y = h,3*h
        if e==3*h:
            dest = F[0][0]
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



def exact(T,used):
    for j in range(3):
        if Counter(T[e][j] for e in used)!=Counter({i:1 for i in range(len(T)//3)}):
            return False
    return True


def matching(G,part):
    if not all(G.has_node(i) for i in part):
        return None
    M = nx.bipartite.maximum_matching(G,top_nodes=part)
    if len(M)!=2*len(part):
        return None
    return [G[i][M[i]]['e'] for i in sorted(part)]


def recipes(T):
    """Run once per guessed ordering of the two pure shores."""
    q = len(T)//3
    A = set(range(q))
    G = nx.Graph()
    G.add_edges_from((i,~z) for i,j,z in T)
    if G.number_of_edges()!=len(T):
        return
    largest = max(nx.connected_components(G),key=len)
    xp = A&largest
    if 4*len(xp)!=3*q:
        return
    zp = {~i for i in largest-A}
    a = [e for e,(i,j,z) in enumerate(T) if i not in xp]
    U = buckets(T,a,1)
    big = [j for j in U if len(U[j])==2]
    if len(big)!=1 or len(U)!=len(xp)-1:
        return
    double, = big
    for orphan in sorted(A-U.keys()):
        yp = set(U)|{orphan}
        B = [e for e,(i,j,z) in enumerate(T) if i in xp and j not in yp]
        b = {T[e][0]:e for e in B}
        if len(B)!=len(xp) or set(b)!=xp:
            continue
        H = nx.Graph()
        for e,(i,j,z) in enumerate(T):
            if i in xp and j in yp:
                H.add_edge(i,~j,e=e)
        hit = matching(H,xp)
        if not hit:
            continue
        # On the intended graph the internal subgraph has one cycle.
        # Forbid one matching edge at a time to find the other option.
        seen = set()
        for remove in [None]+hit:
            S = H.copy()
            if remove is not None:
                i,j,_ = T[remove]
                S.remove_edge(i,~j)
            cset = hit if remove is None else matching(S,xp)
            if not cset or frozenset(cset) in seen:
                continue
            seen.add(frozenset(cset))
            c = {T[e][0]:e for e in cset}
            inv = {T[e][2]:T[e][0] for e in cset}
            if set(inv)!=zp:
                continue
            twin = {i:inv[T[b[i]][2]] for i in xp}
            if any(twin[i]==i or twin[twin[i]]!=i for i in xp):
                continue
            for first,second in [U[double],U[double][::-1]]:
                links = {i:(second if j==orphan else first if j==double else U[j][0])
                         for i,j in ((i,T[c[i]][1]) for i in xp)}
                J = [i for i in xp if links[i] in (first,second)]
                omit = set(J)|{twin[i] for i in J}
                L = nx.Graph()
                for i in xp-omit:
                    k = twin[i]
                    if i>=k:
                        continue
                    u,_,v = T[links[i]]
                    w,_,z = T[links[k]]
                    L.add_edge(tuple(sorted((u,w))),tuple(sorted((~v,~z))),e=i)
                left = {i for i in L if min(i)>=0}
                if len(left)*2!=q-len(xp):
                    continue
                chosen = matching(L,left)
                if not chosen:
                    continue
                live = set(chosen)|{twin[i] for i in chosen}
                ans = ({links[i] for i in live}|{b[i] for i in live}|
                       {c[i] for i in xp-live})
                if exact(T,ans):
                    yield ans


def recover(C):
    M = RainbowSource(C)
    T = M.triples
    for U in (T,[(y,x,z) for x,y,z in T]):
        for ans in recipes(U):
            word = M.old_word(ans,pay=False)
            assert not literal_score(C,word)
            return word


def native(M,key):
    # Seek a parity pair in the actual decoded exact-one system. Equality
    # and the common-shore product then force the requested bit to zero.
    T = M.triples
    n = len(T)
    i, = [i for i,((rare,switch),c) in enumerate(zip(M.local,M.source.cores))
          if c.sites[rare.bit_length()-1]==abs(key)]
    rare,switch = M.local[i]
    assert bool(rare&switch)==(key<0)
    A = {}
    def rem(w):
        while w.bit_length() in A:
            w ^= A[w.bit_length()]
        return w
    for j in range(3):
        for row in buckets(T,range(n),j).values():
            x = rem(1+sum(2<<e for e in row))
            if x:
                A[x.bit_length()] = x
    for e,t in enumerate(T):
        if e!=i and any(u==v for u,v in zip(t,T[i])) and rem((2<<i)^(2<<e))==0:
            return e
    raise AssertionError("missing parity consequence")


def pullback(F):
    """Image of every rare literal. +/-1 denote constants. Others are
    signed selected-edge literals on the graph with one colour deleted.
    """
    h = len(F[0])
    deleted = F[0][0]
    A = {}
    var = {}
    for e in range(6*(h+3)):
        i,j = divmod(e%(3*(h+3)),3)
        if i<h:
            if F[j][i]==deleted:
                v = -1
            else:
                v = 2+3*i+j
                var[v] = i,F[j][i]
        else:
            v = 1 if j==0 else -1
        for k,x in enumerate((v,v,-v,-1)):
            A[4*e+k] = x
    return A,var


def translate(A,K):
    P = {}
    for i,x in A.items():
        for a,w in enumerate((x,-x,-x)):
            v = K[3*i+a+1]
            P[abs(v)] = w if v>0 else -w
    return P


def literal(P,u):
    return P[abs(u)]*(1 if u>0 else -1)


def check_source(C,P,var):
    """Check each violation over the integers before passing to any field."""
    R = Counter()
    left = {}
    for i,(v,w) in var.items():
        left.setdefault(v,[]).append(-i)
    for row in C:
        f = [-literal(P,x) for x in row]
        if -1 in f:
            R['zero'] += 1
            continue
        f = [x for x in f if x!=1]
        if any(-x in f for x in f):
            R['field'] += 1
            continue
        if any(min(a,b)>0 and (var[a][0]==var[b][0] or var[a][1]==var[b][1])
               for a,b in combinations(f,2)):
            R['pair'] += 1
            continue
        assert f and max(f)<0 and sorted(f)==sorted(left[var[-f[0]][0]])
        R['pigeon'] += 1
    return R


def compare(h,seed):
    F = pattern(h)
    T,a,b = triples(F)
    A,var = pullback(F)
    q = len(T)//3
    assert len(var)==3*(h-1) and A[a]==1 and A[b]==-1
    C,K = transformed(printed_rows(q,T),Random(seed))
    key = K[3*a+1]
    assert len(C)==15*q and len(K)==9*q
    P = translate(A,K)
    assert literal(P,key)==1
    P[9*q+1] = P[9*q+2] = -1
    D = force(C,key)
    R = check_source(D,P,var)
    assert R['pigeon']==4*h
    assert len(P)==9*q+2 and sum(R.values())==15*q+4
    # Difference of the two native shore sums.
    X = {i for i,t in enumerate(T) if t[0]<h}
    Z = {i for i,t in enumerate(T) if t[2]<h}
    assert X-Z=={b} and Z-X=={a} and T[a][1]==T[b][1]
    M = RainbowSource(C)
    mate = native(M,key)
    assert abs(K[3*b+1]) in M.source.cores[mate].sites
    W = recover(C)
    assert W and not literal_score(C,W)
    U = W | {9*q+1:1,9*q+2:0}
    assert literal_score(D,U)==1 and literal_score(force(C,-key),U)==0
    print(h,q,seed,key,len(P),len(D),dict(R),flush=True)


if __name__=='__main__':
    for h in [3,5,12,40]:
        for seed in (37,38):
            compare(h,seed)
