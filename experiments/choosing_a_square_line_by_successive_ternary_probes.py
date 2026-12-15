"""One verified word by successive F3 tests on a public square chart.

The uncontracted test uses only the displayed product equations. The
optional acceleration detects affine links between factors and verifies
independence of all their interior parameters. A failed probe is an
obstruction to its *current* prefix. A stalled search returns None.
"""
from collections import defaultdict
from math import comb

import numpy as np
import finding_a_cover_by_one_ternary_equation_per_square as f
from reading_overlapping_squares_of_a_ternary_transport import partitions, frames
from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure, reduce_affine, requested_index, literal_score, force,
)


def independent(A):
    A = A.copy()%3
    cols = []
    for i in range(A.shape[1]):
        live = np.flatnonzero(A[:,i])
        if len(live):
            j = live[0]
            A = (A-np.outer(A[:,i],A[j]*A[j,i]))%3
            cols.append(i)
    return cols


def close(H,pins,d):
    if pins:
        F = reduce_affine(H[list(pins)])
        if F is None:
            return None
        H = H@F%3
    P = Closure(H.shape[1]-1,d,[(a,b,0) for a,b in zip(H[::2],H[1::2])],True)
    if 1 in P.tab:
        return None
    return P


def dimensions(P,n,d):
    m = comb(n+d-1,d-1)
    return P.n-len(P.tab),m-sum(i<=m for i in P.tab)


def multiplication(P,n,d):
    """Action on the nonpivot columns, with column vectors of coefficients."""
    from a_missing_pair_in_the_cubic_ternary_space import monomials
    B = monomials(n,d)
    pos = {m:i for i,m in enumerate(B)}
    free = [m for i,m in enumerate(B) if i+1 not in P.tab]
    if not free or len(free[-1])>=d:
        return None
    coords = {pos[m]:i for i,m in enumerate(free)}
    A = np.zeros((n,len(free),len(free)),int)
    for i in range(n):
        for j,m in enumerate(free):
            b = (1<<pos[tuple(sorted(m+(i,)))],0)
            while b[0] or b[1]:
                w = P.reduced(b)
                t = max(a.bit_length() for a in w)-1
                if t<0:
                    break
                a = int(w[0].bit_length()<t+1)
                A[i,coords[t],j] = 1+a
                b = (w[0]^(int(a==0)<<t),w[1]^(a<<t))
    return A


def check_operators(A):
    return (sum(int((x@x@x%3!=x).any()) for x in A),
            sum(int(((x@y-y@x)%3).any()) for i,x in enumerate(A) for y in A[:i]))


def images(H,A):
    k = A.shape[1]
    op = np.concatenate([A,np.eye(k,dtype=int)[None]],axis=0)
    return (H@op.reshape(len(op),-1)%3).reshape(len(H),k,k)


def check_restrictions(X,chosen):
    return not chosen or len(independent(np.hstack([X[i] for i in chosen])))<X.shape[1]


class Paths:
    def __init__(self,H,unfixed):
        # Match shifted pairs before (not after) the requested pin.
        same = defaultdict(list)
        for i,r in enumerate(unfixed):
            t = np.flatnonzero(r[:-1])
            if len(t):
                w = r*r[t[0]]%3
                same[tuple(w[:-1])].append((i,w[-1]))
        mate = {}
        for group in same.values():
            if len(group)==2:
                (i,a),(j,b) = group
                if a!=b and i//2!=j//2:
                    mate[i] = j
                    mate[j] = i
        seen = set()
        self.map = {}
        ends = []
        free = []
        self.length = []
        for i in range(len(H)):
            if i in seen or i in mate:
                continue
            start = i
            j = 0
            while True:
                seen.update((i,i^1))
                self.map[i] = (len(ends),j)
                self.map[i^1] = (len(ends)+1,j)
                j += 1
                if (i^1) not in mate:
                    ends.extend([start,i^1])
                    break
                free.append(i^1)
                i = mate[i^1]
            self.length.append(j)
        if len(seen)!=len(H):
            raise ValueError("cyclic factor group")
        cols = independent(H[ends,:-1])
        if len(independent(H[ends+free,:-1])) != len(cols)+len(free):
            raise ValueError("internal coordinate constraint")
        self.H = H[ends][:,cols+[-1]]
        self.cache = {}
        self.operators = None

    def allow(self,choices,d):
        left,right = {},{}
        for i in choices:
            e,j = self.map[i]
            if e%2:
                right[e] = min(j,right.get(e,j))
            else:
                left[e] = max(j,left.get(e,j))
        if any(e+1 in right and j>=right[e+1] for e,j in left.items()):
            return False
        key = tuple(sorted(set(left)|set(right)))
        if d=='matrix':
            if self.operators is None:
                P = close(self.H,[],4)
                if P is None:
                    return False
                A = multiplication(P,self.H.shape[1]-1,4)
                if A is None or check_operators(A)!=(0,0):
                    raise ValueError("matrix certificate absent")
                self.operators = images(self.H,A)
            return check_restrictions(self.operators,key)
        if (d,key) not in self.cache:
            self.cache[d,key] = close(self.H,key,d) is not None
        return self.cache[d,key]


class Trial:
    def __init__(self,C,key):
        self.C,self.key = C,key
        self.M = f.RainbowSource(C)
        self.req = requested_index(self.M,key)
        sides,E = f.identify(self.M.triples,parallel=True)
        self.D = next(d for P in partitions(sides,E) if (d:=frames(E,P)[1]))
        self.E,self.sides = E,sides
        self.rows = list(f.port_rows(E,self.D))
        U,L = f.equations(self.rows)
        e,c = next((i,x) for i,(_,_,G) in enumerate(E)
                   for (x,_),t in G.items() if t==self.req)
        self.ports = sorted(p for _,ps,_ in self.D for p in ps[2:])
        if e not in self.ports:
            raise ValueError("only external arc requests")
        self.fix = f.plus(f.L(1+e),f.L(0,-c))
        def array(packed):
            return np.array([[f.value(z,f.L(j+1)) for j in self.ports+[-1]] for z in packed])
        self.U,self.L,self.V = U,L,array(L)
        self.unfixed = self.V@reduce_affine(array(U))%3
        F = reduce_affine(array(U+[self.fix]))
        if F is None:
            raise ValueError("inconsistent conservation")
        self.H = self.V@F%3

    def word(self,chosen):
        s = f.solution(self.U+[self.fix]+[self.L[i] for i in chosen])
        if not s:
            return None
        J = f.lift(self.E,self.D,self.rows,s)
        if self.req not in J:
            return None
        W = self.M.old_word(J,pay=False)
        if not W or literal_score(self.C,W) or W[abs(self.key)]!=int(self.key>0):
            return None
        assert not literal_score(force(self.C,self.key),W|{len(W)+1:1,len(W)+2:0})
        return W

    def search(self,d,log,compressed=False,order=None):
        if compressed:
            P = Paths(self.H,self.unfixed)
            log.append(('paths',P.length,P.H.shape))
        chosen = []
        if order is None:
            order = range(0,len(self.H),2)
        for i in order:
            for j in (i,i^1):
                prefix = chosen+[j]
                ok = P.allow(prefix,d) if compressed else close(self.H,prefix,d) is not None
                if ok:
                    chosen = prefix
                    break
            else:
                log.append(('lost',chosen))
                return None
        log.append(('choice',chosen))
        return self.word(chosen)
