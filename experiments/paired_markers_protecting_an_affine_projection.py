"""Compare singular affine changes on reached slices of the public formula.

Two affine questions. Use the minimum number of layers from the sufficient
bound. Saturate the guard-column budget as well as the free-column budget.
Every proper signed row is tested on each of the six-bit private inputs.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from forced_public_choices_in_two_activation_halves import ternary
from testing_unequal_private_dimensions_on_two_signed_words import (
    CORE, B, SYMBOLS, group, core,
)

ALL=(1<<64)-1
VAL=[sum(((y>>i)&1)<<y for y in range(64)) for i in range(6)]


def affine(c):
    a=ALL if c&1 else 0
    for j,b in enumerate(VAL):
        if c>>(j+1)&1:
            a ^= b
    return a


def loss(c,v):
    a=ALL
    for j in c:
        a&=v[abs(j)]^(ALL if j>0 else 0)
    return a


BAD=Counter(loss(c,[0]+VAL) for c in CORE)
assert len(BAD)==20


class Layout:
    def __init__(self,other=7):
        self.q=2
        self.r=7*self.q+self.q+3
        self.other=other
        p=1
        while p*(p-1)//2 < 2*(3+(self.r-1)*(B+p)):
            p+=1
        self.p=p
        self.n=3+self.r*(B+p)
        self.layers=range(self.r)
        self.g=[4+i*(B+p) for i in self.layers]
        self.slots=[range(g+B,g+B+p) for g in self.g]
        self.names=range(1,self.n+1)
        self.blocks=[range(g,g+B+p) for g in self.g]
        self.pair=[]
        for block,S in zip(self.blocks,self.slots):
            starts=combinations(S,2)
            self.pair.append({(t,z):next(starts)
                              for t in self.names if t not in block for z in (0,1)})

    def rows(self):
        for w in range(8):
            if w not in (0,self.other):
                yield tuple(-j if w>>(j-1)&1 else j for j in (1,2,3))
        for g,S,edges in zip(self.g,self.slots,self.pair):
            yield from group(g)
            for j in S:
                yield from ternary((-j,g),self.n)
            for (t,z),(u,v) in edges.items():
                yield (-u,-v,t if z else -t)

    def lift(self,x,active=(),marked=None):
        data=[0]*(self.n+1)
        for t in (1,2,3):
            data[t]=ALL if x>>(t-1)&1 else 0
        for i in active:
            g=self.g[i]
            data[g:g+B]=map(affine,SYMBOLS)
        if marked:
            for k,v in marked.items():
                data[k]=v
        return data


class Signed:
    def __init__(self,p,rng):
        self.p=p
        order=list(p.names)
        rng.shuffle(order)
        self.col=[0]+[j if rng.randrange(2) else -j for j in order]
        self.rows=[]
        by_scope=Counter()
        for c in p.rows():
            C=tuple(self.col[t] if t>0 else -self.col[-t] for t in c)
            assert len(set(map(abs,C)))==3
            by_scope[tuple(sorted(map(abs,C)))]+=1
            self.rows.append(C if rng.randrange(2) else C[::-1])
        rng.shuffle(self.rows)
        self.scope=[k for k,m in by_scope.items() if m==6]

    def public(self,w):
        out=[0]*(self.p.n+1)
        for j,c in enumerate(self.col):
            out[abs(c)]=w[j]^(ALL if c<0 else 0)
        return out

    def check(self,w,count,extra=None):
        z=self.public(w)
        a=Counter(loss(c,z) for c in self.rows)
        del a[0]
        expected=Counter({k:count for k in BAD})
        if extra:
            expected[extra]+=1
        assert a==expected,(count,a-expected,expected-a)
        return z


def echelon(columns):
    """Binary column rank, retaining indices of chosen pivots."""
    choices={}
    for i,u in enumerate(columns):
        while u:
            b=u.bit_length()
            if b not in choices:
                choices[b]=u,i
                break
            u ^= choices[b][0]
    return [i for _,i in choices.values()]


class Paths:
    def __init__(self,p,public,rng):
        self.p=p
        self.public=public
        q=p.q
        k=7*q
        self.masks=[0]+[rng.randrange(1<<q) for _ in p.names]
        col=public.col
        # Reserve layers 0 and 1. In layers 2.. the activation columns
        # have rank 14. Set their sum to zero so all guards can rise.
        while True:
            coeff=[rng.randrange(1<<k) for _ in range(k)]
            if len(echelon(coeff))==k:
                break
        coeff.extend(rng.randrange(1<<k) for _ in range(q))
        s=0
        for c in coeff:
            s^=c
        coeff.append(s)
        self.active=range(2,p.r)
        for i,c in zip(self.active,coeff,strict=True):
            for j in range(B):
                v=sum(((c>>(7*t+j))&1)<<t for t in range(q)) if j<7 else 0
                self.masks[abs(col[p.g[i]+j])]=v
        cols=[]
        for i in self.active:
            v=0
            for j,a in enumerate(SYMBOLS):
                b=self.masks[abs(col[p.g[i]+j])]
                for t in range(q):
                    if b>>t&1:
                        v^=a<<(7*t)
            cols.append(v)
        assert coeff==cols and echelon(cols)==list(range(k))
        available=list(self.active)[k:]
        self.final=available.pop()
        self.pivots=[]
        for j,i in enumerate(available):
            # In each successive layer the first free position is new.
            h=p.slots[i][0]
            self.pivots.append(h)
            self.masks[abs(col[h])]=1<<j
        assert len(self.pivots)==q
        # Require distinct reached answers, with neither sign handed in.
        v=0
        for j in (1,2,3):
            if p.other>>(j-1)&1:
                v^=self.masks[abs(col[j])]
        self.masks[abs(col[3])]^=v^3
        assert p.other&4

    def points(self,raw):
        out=[0]*self.p.q
        for i,m in enumerate(self.masks):
            for j in range(self.p.q):
                if m>>j&1:
                    out[j]^=raw[i]
        return tuple(out)

    def changes(self,u,v,a,b):
        M={u:a,v:b}
        for z,c in ((u,a),(v,b)):
            perm=abs(self.public.col[z])
            for i,h in enumerate(self.pivots):
                if self.masks[perm]>>i&1:
                    M[h]=M.get(h,0)^c
        return M


def press(other,seed):
    p=Layout(other)
    rng=Random(seed)
    public=Signed(p,rng)
    queries=Paths(p,public,rng)
    words=[public.check(p.lift(x),0) for x in (0,other)]
    reached=[queries.points(w) for w in words]
    assert all(u^v==ALL for u,v in zip(*reached))
    print("signed",other,p.n,len(public.rows),"layers",p.r,"slots",p.p,
          "reached",[tuple(int(bool(z)) for z in a) for a in reached],flush=True)
    # No assertion about unrestricted cuts. Test a clause-only shortcut.
    assert len(public.scope)==1
    A=public.scope[0]
    rows=[set(c) for c in public.rows if tuple(sorted(map(abs,c)))==A]
    live=[w for w in product((1,-1),repeat=3)
          if all(not C.isdisjoint({v*t for v,t in zip(A,w)}) for C in rows)]
    assert len(live)==2
    chosen=next(j for j,x,y in zip(A,*live) if x!=y)
    assert words[0][chosen]^words[1][chosen]==ALL
    # Score changes relative to a pinned word and the opposite sign.
    active=queries.active
    ycount=len(active)
    targets=[3,p.g[0],p.g[0]+1,p.g[0]+12,p.slots[0][0],p.g[1]]
    checked=0
    for s in (0,1):
        y=(0,other)[s]
        x=other^y
        for t,z in product(targets,(0,1)):
            u,v=p.pair[queries.final][t,z]
            for a,b in ((0,0),(ALL,0),(0,ALL)):
                data=p.lift(y,active,queries.changes(u,v,a,b))
                trial=public.check(data,ycount)
                assert queries.points(trial)==reached[s]
                checked+=1
            old=[0] if t>3 else []
            marker={p.slots[0][0]:ALL} if t in p.slots[0] else {}
            source=p.lift(x,old,marker)
            L=source[t]^(0 if z else ALL)
            start=queries.points(public.public(source))
            for a,b in ((0,0),(ALL,0),(0,ALL),(ALL,L)):
                changes=queries.changes(u,v,a,b)
                data=p.lift(x,old+list(active),marker|changes)
                trial=public.check(data,ycount+len(old))
                assert queries.points(trial)==start
                checked+=1
            # Unconditionally raising both markers loses just this row
            # exactly on the points with the wrong target literal.
            changes=queries.changes(u,v,ALL,ALL)
            data=p.lift(x,old+list(active),marker|changes)
            public.check(data,ycount+len(old),L^ALL)
            checked+=1
    print("chosen",chosen,"activation arrays",checked,"point tests",64*checked,flush=True)


def cubic():
    W={}
    for m in BAD:
        while m:
            i=m.bit_length()
            if i not in W:
                W[i]=m
                break
            m ^= W[i]
    def member(m):
        while m:
            i=m.bit_length()
            if i not in W:
                return False
            m^=W[i]
        return True
    shifts=list(map(affine,range(128)))
    assert len(W)==20 and len(set(shifts))==128
    H,L=VAL[0],ALL^VAL[1]
    assert H&L
    counts=Counter()
    for u,v in product(shifts,repeat=2):
        trial=(u&v&H,(u^ALL)&v&H,u&(v^ALL)&H,(u^ALL)&(v^L)&H)
        k=next((i for i,z in enumerate(trial) if not member(z)),4)
        counts[k]+=1
        assert k<4
    assert counts[3] and counts[1]
    print("cubic first exit",sorted(counts.items()),flush=True)


if __name__=="__main__":
    core()
    cubic()
    press(7,641006)
    press(6,641007)
