"""An opened square piece from its two exposed half-edges.

Every tested obstruction is membership in a formal PC space. Extend the
binary low-degree evaluation split of 5618177b8 over F3 only for the
positive comparison. No list of allowed endpoint pairs is supplied.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

import numpy as np
from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure, identify, packedadd, reduce_affine,
)
from lifting_a_signed_reading_over_a_cactus_of_square_pieces import missing


def monomials(n,d):
    return [t for i in range(d+1) for t in combinations_with_replacement(range(n),i)]


def member(P,d,factors):
    factors = list(factors)
    if not factors:
        return 1 in P.tab
    n = len(factors[0])-1
    mons = monomials(n,d)
    p = {():1}
    for f in factors:
        b = Counter()
        for a,x in p.items():
            for i,k in enumerate(f):
                if k:
                    b[tuple(sorted(a+(i,))) if i<n else a] += x*int(k)
        p = b
    assert len(mons)==P.n and set(p)<=set(mons)
    mask = tuple(sum(1<<i for i,a in enumerate(mons) if p[a]%3==u) for u in [1,2])
    return P.reduced(mask)==(0,0)


def null_columns(A):
    B = A.copy()%3
    j = 0
    piv = []
    free = []
    for i in range(B.shape[1]):
        live = np.flatnonzero(B[j:,i])
        if len(live):
            a = j+live[0]
            B[[a,j]] = B[[j,a]]
            r = B[j]*B[j,i]%3
            B = (B-np.outer(B[:,i],r))%3
            B[j] = r
            piv.append(i)
            j += 1
        else:
            free.append(i)
    U = np.zeros((B.shape[1],len(free)),int)
    U[free,:] = np.eye(len(free),dtype=int)
    U[piv,:] = -B[:j,free]%3
    assert not (A@U%3).any()
    return U


def split(P,n,d):
    mons = monomials(n,d)
    idx = {m:i for i,m in enumerate(mons)}
    assert len(mons)==P.n
    free = [m for i,m in enumerate(mons) if i+1 not in P.tab]
    if not free or len(free[-1])>=d:
        return None
    # The projection of a solution evaluation to the free columns
    # determines it. Compare X_i times each free column to b times it.
    pos = {idx[m]:j for j,m in enumerate(free)}
    def normal(m):
        p = (1<<idx[m],0)
        out = np.zeros(len(free),int)
        while p[0] or p[1]:
            j = max(p[0].bit_length(),p[1].bit_length())-1
            k = int(p[0].bit_length()<j+1)
            if j in pos:
                out[pos[j]] = k+1
                p = (p[0]^(int(k==0)<<j),p[1]^(k<<j))
            else:
                w = P.tab[j+1]
                p = packedadd(p,w if k else w[::-1])
        return out

    states = {():np.eye(len(free),dtype=int)}
    count = 0
    for i in range(n):
        M = np.stack([normal(tuple(sorted(m+(i,)))) for m in free])
        kids = {}
        for path,V in states.items():
            W = M@V%3
            for a in range(3):
                Q = null_columns(W-a*V)
                count += 1
                if Q.shape[1]:
                    kids[path+(a,)] = V@Q%3
        assert sum(t.shape[1] for t in kids.values())<=sum(t.shape[1] for t in states.values())
        states = kids
    return states,count


class Piece:
    """Keep global edge names, expose one local label at each cut."""
    def __init__(self,E,S,pins=(),*,terminal_count=2):
        S = sorted(S)
        edges = [e for e,(u,v,_) in enumerate(E) if u in S or v in S]
        self.ends = [e for e in edges if any(a not in S for a in E[e][:2])]
        assert len(self.ends)==terminal_count
        self.vars = {t:i for i,t in enumerate(t for e in edges for t in E[e][2].values())}
        A = {u:[] for u in S}
        for e in edges:
            u,v,G = E[e]
            for j,w in enumerate((u,v)):
                if w in A:
                    A[w].append((e,{xy[j]:self.vars[t] for xy,t in G.items()}))
        n = 2*len(S)
        I = np.eye(n+1,dtype=int)
        forms = {}
        R = [[self.vars[t] for t in E[e][2].values()] for e in edges]
        for i,u in enumerate(S):
            assert len(A[u])==3
            for j,(e,_) in enumerate(A[u]):
                forms[e,u] = I[2*i]+j*I[2*i+1]
            for b in range(3):
                R.append([p[b] for _,p in A[u]])
        self.rows = R
        eq = []
        self.col = {}
        for e in edges:
            u,v,G = E[e]
            g = dict(G.keys())
            m,c = (g[1]-g[0])%3,g[0]
            assert m and all((m*x+c-y)%3==0 for x,y in G)
            if v in S:
                rev = m*(forms[e,v]-c*I[-1])
                if u in S:
                    eq.append(rev-forms[e,u])
            self.col[e] = forms[e,u] if u in S else rev
        self.terms = {(e,x):self.vars[t] for e in self.ends for (x,_),t in E[e][2].items()}
        B = np.eye(len(self.vars)+1,dtype=int)
        sums = [sum(B[b] for b in r)-B[-1] for r in R]
        for e,x in pins:
            sums.append(B[self.terms[e,x]]-B[-1])
            eq.append(self.col[e]-x*I[-1])
        self.N = reduce_affine(np.stack(sums))
        H = reduce_affine(np.stack(eq))
        self.Y = I[1:-1:2]@H%3
        self.col = {e:h@H%3 for e,h in self.col.items()}

    def slopes(self,d):
        return Closure(self.Y.shape[1]-1,d,[(a,a,1) for a in self.Y],True)

    def native(self,d):
        return Closure(self.N.shape[1]-1,d,
                       ((self.N[a],self.N[b],0) for r in self.rows for a,b in combinations(r,2)))

    def tests(self,pins,slopes):
        for e,x in pins:
            if slopes:
                f = self.col[e]
                for b in range(3):
                    if b!=x:
                        yield f-b*np.eye(len(f),dtype=int)[-1]
            else:
                yield self.N[self.terms[e,x]]

    def options(self,P):
        states,trials = split(P,self.N.shape[1]-1,3)
        outcomes = {}
        choices = Counter()
        for pt in states:
            bits = self.N@np.array(pt+(1,))%3
            assert all(b in (0,1) for b in bits)
            assert all(sum(bits[b] for b in r)==1 for r in self.rows)
            key = tuple(next(x for x in range(3) if bits[self.terms[e,x]]) for e in self.ends)
            choices[key]+=1
            outcomes[key] = {t for t,i in self.vars.items() if bits[i]}
        return outcomes,choices,trials


def standalone():
    # Reindex the right half-edge independently of the left one.
    S,E = identify(missing())
    u,v,G = E[0]
    assert G=={(x,x):x for x in range(3)}
    E[0] = (u,-1,G)
    E.append((-2,v,{(x,x):90+x for x in range(3)}))
    target = [(0,1),(30,0)]
    for pins in [[],target[:1],target[1:],target]:
        B = Piece(E,range(len(S)),pins)
        rem = [t for t in target if t not in pins]
        for slopes in (False,True):
            for d in range(2,5 if slopes and not pins else 4):
                P = B.slopes(d) if slopes else B.native(d)
                n = (B.Y if slopes else B.N).shape[1]-1
                ranks = [sum(i<=comb(n+j,j) for i in P.tab) for j in range(d+1)]
                factors = list(B.tests(rem,slopes))
                hit = len(factors)<=d and member(P,d,factors)
                print('open',pins,'slope' if slopes else 'bits',d,P.summary(),ranks,hit)
                assert hit==(d==(4 if slopes and not pins else 3))
                assert (1 in P.tab)==(hit and len(pins)==2)
                if not pins and not slopes and d==3:
                    _,a,cost = B.options(P)
                    assert sum(a.values())==44 and len(a)==8 and not a[1,0]
                    print('split',cost,sorted(a.items()))


if __name__=='__main__':
    assert __debug__
    standalone()
