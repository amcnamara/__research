"""One actual slot solution serving several parities at once.

Use the pinned cyclic promise. Report 'outside' on failure to find a
common splitting bit. This is distinct from an impossible signature.
"""
from functools import reduce
from operator import xor
from math import isqrt

from spanning_the_signed_slot_words_by_moving_five_spares import (
    public,patterns,moves,fill,input_groups,lifted)


def columns(n,perms):
    return [(1<<len(perms))-1]+[
        sum(int(p[i]==j)<<k for k,p in enumerate(perms))
        for i in range(n) for j in range(n)]


def elimination(rows):
    B = {}
    for i,x in enumerate(rows):
        c = 1<<i
        while x:
            j = x.bit_length()
            if j not in B:
                B[j] = x,c
                break
            v,u = B[j]
            x ^= v
            c ^= u
    def solve(x):
        c = 0
        while x:
            if x.bit_length() not in B:
                return None
            v,u = B[x.bit_length()]
            x ^= v
            c ^= u
        return c
    return solve,len(B)


def partition(P,primary,gates,want,stats):
    # The printed names are affine combinations of primaries, products
    # and constants. Checking gates certifies the same split for every
    # possible future query. If desired check only the supplied queries.
    affine,a = elimination(P)
    B = list(dict.fromkeys(gates))
    _,r = elimination(P+B)
    stats['ranks'] = (a,r)
    if a==r:
        return None,[(0,[affine(x) for x in want])]
    if r>2*a-2:
        return
    candidates = {}
    for x,v in primary.items():
        assert affine(v) is not None
        if v not in (0,P[0]):
            candidates.setdefault(min(v,v^P[0]),x)
    stats['candidates'] = len(candidates)
    for x in candidates.values():
        T = primary[x]
        quad,b = elimination(P+[T&u for u in P])
        if b<r or any(quad(u) is None for u in B):
            continue
        def section(x,h):
            c = quad(x)
            assert c is not None
            return (c&((1<<len(P))-1)) ^ ((c>>len(P)) if h else 0)
        return x,[(h,[section(v,h) for v in want]+[affine(T)]) for h in (0,1)]


class Trial:
    def __init__(self,rows):
        self.rows = tuple(map(tuple,rows))
        n,F,self.expand,_,free = public.acquire(self.rows)
        assert not free
        self.keys,self.gates = input_groups(self.rows)
        assert len(self.keys)==n
        self.M,y,self.back = public.choices(n,F)
        self.choices,self.order = patterns(self.M,y)
        self.n = len(self.order)
        self.ball = [p for _,p in moves(self.n,5)] if self.n else []
        self.P = columns(self.n,self.ball)
        self.cache = {}

    def primary(self,i,perm):
        p,z = self.choices[i]
        t = fill(p,z,(self.order[j] for j in perm))
        return self.back(sum(U[v] for U,v in zip(self.M,t)))

    def batch(self,i):
        if i not in self.cache:
            self.cache[i] = lifted(
                self.rows,self.keys,[self.primary(i,p) for p in self.ball])
        return self.cache[i]

    def split(self,i,queries,stats,all_gates=True,data=None):
        if data is None:
            data = self.batch(i)
        primary = {a:data[a] for a in self.keys}
        values = [reduce(xor,(data[j] for j in U),0) for U in queries]
        return partition(self.P,primary,[data[a] for a in self.gates] if all_gates
                         else values,values,stats)

    def radius(self,queries,target):
        """Universal fallback. Charge the product of all answer indicators."""
        assert 0<=target<1<<len(queries)
        if not self.choices:
            return 'empty',None
        ball = [p for _,p in moves(self.n,4*len(queries)+1)]
        for i in range(len(self.choices)):
            D = self.batch(i) if ball==self.ball else lifted(
                self.rows,self.keys,[self.primary(i,p) for p in ball])
            feasible = (1<<len(ball))-1
            for j,U in enumerate(queries):
                x = reduce(xor,(D[a] for a in U),0)
                feasible &= x if target>>j&1 else ~x
            if feasible:
                pos = (feasible&-feasible).bit_length()-1
                w = self.expand(self.primary(i,ball[pos]))
                assert all(any(w[abs(a)]==int(a>0) for a in c) for c in self.rows)
                assert all(reduce(xor,(w[a] for a in q),0)==((target>>j)&1)
                           for j,q in enumerate(queries))
                return 'verified',w
        return 'empty',None

    def joint(self,queries,target,*,all_gates=False):
        assert 0<=target<1<<len(queries)
        missing = False
        for i in range(len(self.choices)):
            split = self.split(i,queries,{},all_gates)
            if split is None:
                missing = True
                continue
            name,cases = split
            for b,rows in cases:
                perm = labels(self.n,rows,target|(b<<len(queries)))
                if perm is None:
                    continue
                w = self.expand(self.primary(i,perm))
                assert all(any(w[abs(a)]==int(a>0) for a in c) for c in self.rows)
                assert all(reduce(xor,(w[a] for a in q),0)==((target>>j)&1)
                           for j,q in enumerate(queries))
                if name is not None:
                    assert w[name]==b
                return 'verified',w
        return ('outside' if missing else 'empty'),None


def colors(n,r):
    """Elementary perfect hashing into O(r^2) colors."""
    if n<=2*r*r:
        yield list(range(n))
        return
    p = n
    while any(p%d==0 for d in range(2,isqrt(p)+1)):
        p += 1
    for a in range(1,p):
        yield [(a*i%p)%(2*r*r) for i in range(n)]


def palette(n,r):
    """Cover all r-subsets injectively using at most 8r colors."""
    assert 1<=r<=n
    if n<=8*r:
        yield list(range(n))
        return
    left = r//2
    for H in colors(n,r):
        m = max(H)+1
        if m<=8*r:
            yield H
            continue
        for j in range(left,m-(r-left)+1):
            for A in palette(j,left):
                for B in palette(m-j,r-left):
                    C = A+[8*left+x for x in B]
                    yield [C[x] for x in H]


def colorful(D,goal,H,r):
    """One representative per used color set and signature, keeping endpoints."""
    n = len(H)
    types = [1<<h for h in H]
    cycles = {}
    for i in range(n):
        B = {(types[i],i,0):(i,)}
        for _ in range(1,r):
            A,B = B,{}
            for (mask,j,val),path in A.items():
                for k in range(i+1,n):
                    if mask&types[k]:
                        continue
                    tok = mask|types[k]
                    new = val^D[j][k]
                    seq = path+(k,)
                    B[tok,k,new] = seq
                    cycles[tok,new^D[k][i]] = seq
            if not B:
                break
    # Choose disjoint directed cycles. A reused representative would
    # reuse a color, which the table excludes.
    possible = {(0,0):()}
    for (mask,val),seq in cycles.items():
        for (old,g),w in list(possible.items()):
            if old&mask or (old|mask).bit_count()>r:
                continue
            if g^val==goal:
                return w+(seq,)
            possible[old|mask,g^val] = w+(seq,)


def evaluate(n,rows,p):
    x = 1 | sum(2<<(n*i+j) for i,j in enumerate(p))
    return sum(((x&v).bit_count()&1)<<a for a,v in enumerate(rows))


def labels(n,rows,target):
    """Bit 0 is a constant, then the n*n coefficients in row order."""
    if not n:
        return () if target==evaluate(0,rows,()) else None
    base = tuple(range(n))
    goal = target^evaluate(n,rows,base)
    if not goal:
        return base
    r = min(n,2*len(rows)+1)
    W = [[sum(int(bool(v&(2<<(n*i+j))))<<k for k,v in enumerate(rows))
          for j in range(n)] for i in range(n)]
    D = [[a^row[i] for a in row] for i,row in enumerate(W)]
    for H in palette(n,r):
        chosen = colorful(D,goal,H,r)
        if chosen is not None:
            p = list(range(n))
            for seq in chosen:
                for i,j in zip(seq,seq[1:]+seq[:1]):
                    p[i] = j
            assert sorted(p)==list(base) and evaluate(n,rows,p)==target
            return tuple(p)
