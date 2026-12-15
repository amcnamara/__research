"""Compare two F3 presentations on the actual mixed ternaries.

Multiplication is formal. Field and slope constraints are rows, never
automatic reductions of a monomial. A displayed proof rank is the rank
at the stopping time, not necessarily the entire contradictory ideal.
"""
from itertools import combinations,combinations_with_replacement
from random import Random
from collections import Counter
import numpy as np

from signed_and_rational_pairs_on_the_same_false_triple import core
from a_false_colour_with_nonnegative_symmetric_pairs import instance
from rainbow_matchings_in_the_compact_sat_source import RainbowSource,printed_rows,buckets
from check_unconditioned_three_occurrence_native_sources import transformed,literal_score
from choosing_one_signed_cover_by_two_matching_parities import identify
from transporting_ternary_colours_across_a_square_grid import slope
from importing_individual_totals_on_a_signed_cubic_colour_pin import requested_index
from checking_the_signed_ternary_square_witness import grid
from finding_a_cover_by_one_ternary_equation_per_square import read as square
from lifting_the_three_colour_trials_to_every_signed_row import force
from undoing_public_ports_before_choosing_a_signed_triple import read as covers
from testing_a_forced_neighbour_before_the_square_choice import check as local_check


def coordinates(sides,E,req):
    n = 2*len(sides)
    I = np.eye(n+1,dtype=int)
    # Each endpoint is an affine permutation of its port number.
    m = Counter()
    rows = []
    ends = []
    for u,v,p in E:
        l = (I[2*u]+m[u]*I[2*u+1])%3
        r = (I[2*v]+m[v]*I[2*v+1])%3
        m[u]+=1
        m[v]+=1
        q = dict(p.keys())
        s = (q[1]-q[0])%3
        t = q[0]
        assert all((s*x+t-y)%3==0 for x,y in p)
        rows.append(r-s*l-t*I[-1])
        ends.append((l,r))
        for xy,e in p.items():
            if e==req:
                rows.append(l-xy[0]*I[-1])
    assert set(m.values())=={3}
    return np.array(rows)%3,I[1:-1:2],ends


def reduce_affine(rows):
    n = rows.shape[1]-1
    pivots = []
    f = []
    A = rows.copy()%3
    for i in range(n):
        j = np.flatnonzero(A[:,i])
        if not len(j):
            f.append(i)
            continue
        t = j[0]
        r = A[t]*A[t,i]%3
        A = (A-np.outer(A[:,i],r))%3
        pivots = [(x,(p-p[i]*r)%3) for x,p in pivots]
        pivots.append((i,r))
    if A.any():
        return None
    L = np.zeros((n+1,len(f)+1),int)
    L[f+[-1],:] = np.eye(len(f)+1,dtype=int)
    for i,r in pivots:
        L[i] = -r[f+[-1]]%3
    assert not (rows@L%3).any()
    return L


def get(T,j=1,seed=37):
    C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
    M = RainbowSource(C)
    req = requested_index(M,K[3*j+1]) if j is not None else None
    sides,E = identify(M.triples)
    rows,Y,ends = coordinates(sides,E,req)
    F = reduce_affine(rows)
    sums = [[int(i in R) for i in range(len(T))]+[-1]
            for k in range(3) for R in buckets(M.triples,range(len(T)),k).values()]
    if req is not None:
        sums.append([int(i==req) for i in range(len(T))]+[-1])
    N = reduce_affine(np.array(sums))
    return C,K,M,req,sides,E,F,Y,N



def both(T,N):
    for k in range(3):
        for R in buckets(T, range(len(T)), k).values():
            for i,j in combinations(R,2):
                yield N[i],N[j],0
    # a(a-1) follows from the pair exclusions after sum-one elimination.


def packedadd(f,g):
    # Each pair consists of the disjoint positions with coefficients 1,2.
    a,b = f
    c,d = g
    k = ~(a|b)
    l = ~(c|d)
    return (a&l | c&k | b&d, b&l | d&k | a&c)


class Closure:
    def __init__(self,r,degree,equations,field=False):
        mons = [t for d in range(degree+1)
                for t in combinations_with_replacement(range(r),d)]
        self.n = len(mons)
        self.tab = {}
        self.rank = []
        lower = sum(len(t)<degree for t in mons)
        pos = {t:i for i,t in enumerate(mons)}
        ready = []
        def include(f):
            f = self.reduced(f)
            i,j = map(int.bit_length,f)
            p = max(i,j)
            if p:
                if i<j:
                    f = f[::-1]
                self.tab[p] = f
                if p<=lower:
                    ready.append(f)

        for a,b,c in equations:
            q = np.multiply.outer(a,b)
            z = (q+q.T-np.diag(np.diag(q)))%3
            z[-1,-1] = (z[-1,-1]-c)%3
            masks = [0,0,0]
            for i,j in zip(*np.nonzero(np.triu(z))):
                t = () if i==r else (i,) if j==r else (i,j)
                masks[z[i,j]] |= 1<<pos[t]
            include((masks[1],masks[2]))
        if field and degree>=3:
            for i in range(r):
                include((1<<pos[i,i,i],1<<pos[i,]))
        images = [[1<<pos[tuple(sorted(t+(i,)))] for i in range(r)] for t in mons[:lower]]
        self.rank.append(len(self.tab))
        # The degree order puts all possible multipliers' parent rows
        # into the span of the pivots with positions at most lower.
        while ready and 1 not in self.tab:
            done,ready = ready,[]
            for f in done:
                parts = []
                for q in f:
                    w = [0]*r
                    while q:
                        k = q&-q
                        q ^= k
                        row = images[k.bit_length()-1]
                        w = [x|y for x,y in zip(w,row)]
                    parts.append(w)
                for term in zip(*parts):
                    include(term)
                if 1 in self.tab:
                    break
            self.rank.append(len(self.tab))
        if 1 in self.tab:
            assert self.tab[1]==(1,0)
        else:
            # Replay all allowed products independently as a final closure test.
            for i,f in self.tab.items():
                if i<=lower:
                    for j in range(r):
                        m = [0,0]
                        for t,w in enumerate(mons[:lower]):
                            a = pos[tuple(sorted(w+(j,)))]
                            for u in (0,1):
                                if f[u]>>t&1:
                                    m[u] |= 1<<a
                        assert self.reduced(tuple(m))==(0,0)

    def reduced(self,f):
        while (p:=max(f[0].bit_length(),f[1].bit_length())) in self.tab:
            row = self.tab[p]
            f = packedadd(f,row[::-1] if f[0].bit_length()==p else row)
        return f

    def summary(self):
        return self.n,self.rank,1 in self.tab


def compare(T,j,degree,seed):
    C,K,M,r,S,E,F,Y,N = get(T,j,seed)
    assert slope(S,E,r)==F.shape[1]-1
    XY = Y@F%3
    key = K[3*j+1]
    assert square(C,key) is None
    print('signed trial',len(C),key,'dimensions',F.shape[1]-1,N.shape[1]-1,flush=True)
    for d in range(2,degree+1):
        L = Closure(XY.shape[1]-1,d,[(f,f,1) for f in XY],True)
        P = Closure(N.shape[1]-1,d,both(M.triples,N))
        assert (1 in L.tab)==(1 in P.tab)==(d==degree)
        print('cap, slopes, bits',d,L.summary(),P.summary(),flush=True)

    # Keep word generation separate. Decode the actual edge colours and
    # recheck both directions of the chart on all returned words.
    if j==1:
        assert local_check(M,key) is None
        _,ans = covers(C,[])
        by_choice = Counter()
        words = []
        for _,U in ans:
            by_choice[next(i for i in range(3) if
                           U[abs(K[3*i+1])]==int(K[3*i+1]>0))]+=1
            words.append(U)
        assert [by_choice[i] for i in range(3)]==([6,0,6] if len(C)==585 else [38,0,26])
    else:
        assert local_check(M,key) is False
        words = [square(C,K[1])]
    for U in words:
        assert not literal_score(C,U)
        assert literal_score(force(C,key),U|{len(U)+1:0,len(U)+2:1})==1
        selected = set()
        for i,(c,(b,m)) in enumerate(zip(M.source.cores,M.local)):
            name = c.sites[b.bit_length()-1]
            if U[name]==int(not (b&m)):
                selected.add(i)
        star = [[] for _ in S]
        for u,v,p in E:
            (x,y), = [xy for xy,t in p.items() if t in selected]
            star[u].append(x)
            star[v].append(y)
        witness = []
        for V in star:
            assert set(V)=={0,1,2}
            b,a = V[0],(V[1]-V[0])%3
            witness.extend((b,a))
            assert a*a%3==1
            for i,x in enumerate(V):
                for t in range(3):
                    assert (1-(a*i+b-t)**2)%3==(x==t)
        eq,_,_ = coordinates(S,E,None)
        assert not (eq@np.array(witness+[1])%3).any()
    print('checked words',len(words),flush=True)


def reflected(w,seed):
    """A colour pin is stronger than a lone incidence unit below degree two."""
    index = 3+(1-w*w)%3
    C,K,M,r,S,E,F,Y,N = get(grid(w),index,seed)
    assert F is None and slope(S,E,r) is False
    assert N is not None
    Q, = [Q for Q in buckets(M.triples,range(len(M.triples)),2).values() if r in Q]
    # Impose both zero competitors along with the selected incidence.
    assert reduce_affine(N[[j for j in Q if j!=r]]) is None
    print('reflected, key, linear dimension with only the unit',
          len(C),K[3*index+1],N.shape[1]-1,flush=True)


if __name__=='__main__':
    assert __debug__
    for seed in (37,38):
        compare(core(),1,3,seed)
        compare(instance(),1,2,seed)
        compare(grid(3),12,2,seed)
        reflected(3,seed)
        reflected(4,seed)
