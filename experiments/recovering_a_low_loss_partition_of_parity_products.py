"""Recover parts of low total rank loss from the public product list.

Vectors are integers over F2 including the original affine coefficients.
Bit positions in fundamental supports index input columns in greedy order.
"""
from collections import defaultdict
from dataclasses import dataclass

from charging_one_hidden_corner_per_missing_product import Supplemented,raw


def limit(d,t):
    h=2*d+1
    return d*max(1,t+h*t+h*t*(t+1))


@dataclass
class Plan:
    parts: tuple
    rank: int
    loss: int
    long: int
    long_rank: int
    packs: tuple
    merged: int


def partition(columns,h,t):
    """Keep components of short fundamental supports, then repair long ones."""
    if h<1 or t<0 or not all(columns):
        raise ValueError("need positive rank bound and nonzero columns")
    span=raw.Span(columns)
    supports=[span.solve(c) for c in columns]
    basis={i for i,m in enumerate(supports) if m==1<<i}
    assert len(basis)==len(span.basis)
    roots={i:i for i in basis}

    def root(j):
        while roots[j]!=j:
            roots[j]=roots[roots[j]]
            j=roots[j]
        return j

    long=[]
    short=[]
    for j,m in enumerate(supports):
        if m.bit_count()>h:
            long.append(j)
            continue
        i,*rest=raw.bits(m)
        for z in rest:
            roots[root(z)]=root(i)
        short.append((j,i))
    components=defaultdict(list)
    for j,i in short:
        components[root(i)].append(j)

    # Matrix on basis rows and long nonbasis columns.
    rows={i:0 for i in basis}
    for q,j in enumerate(long):
        for i in raw.bits(supports[j]):
            rows[i]|=1<<q
    long_rank=len(raw.Span(rows.values()).basis)
    packs=[]
    merge=set()
    remaining=sorted(i for i in basis if rows[i])
    while True:
        batch=[]
        pivots={}
        for i in remaining:
            m=rows[i]
            while m:
                bit=m.bit_length()
                if bit not in pivots:
                    batch.append(i)
                    pivots[bit]=m
                    break
                m^=pivots[bit]
            if len(batch)>t:
                break
        if len(batch)<=t:
            break
        packs.append(tuple(batch))
        merge.update(root(i) for i in batch)
        remaining=[i for i in remaining if root(i) not in merge]

    pieces=[tuple(C) for a,C in components.items() if a not in merge]
    if long:
        pieces.append(tuple(long+[i for a in sorted(merge) for i in components[a]]))
    rank=len(basis)
    loss=sum(len(raw.Span(columns[i] for i in C).basis) for C in pieces)-rank
    assert sorted(i for C in pieces for i in C)==list(range(len(columns)))
    assert loss==len(raw.Span(rows[i] for i in remaining).basis)<=t
    return Plan(tuple(pieces),rank,loss,len(long),long_rank,tuple(packs),len(merge))


class Recovered(Supplemented):
    def __init__(self,n,H,d,t,*,order=None):
        if d<1 or t<0:
            raise ValueError("invalid budgets")
        super().__init__(n,H)
        self.original_d=self.d
        self.original_loss=self.deficit
        gates=[f for G in self.gates.values() for f in G]
        if order is not None:
            assert sorted(order)==list(range(len(gates)))
            gates=[gates[i] for i in order]
        columns=[raw.multiply(n,2*i+1-b,2*(u|v)+e) for i,b,u,v,e in gates]
        self.plan=partition(columns,2*d+1,t)
        self.deficit=self.plan.loss
        self.gates={}
        self.blocks={}
        self.d=0
        for a,C in enumerate(self.plan.parts):
            G=[gates[j] for j in C]
            self.gates[a]=G
            mask=0
            monomials=set()
            for i,b,u,v,e in G:
                mask|=i|u|v
                monomials.update([i|u,i|v])
            self.blocks[a]=mask
            self.d=max(self.d,len(monomials))
        if self.d>limit(d,t):
            raise ValueError("outside recovered order bound")


def public(N,rows,k,d,t,logs=None):
    """Each reading uses its measured loss and the same input budgets."""
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job=Recovered(r.chart.n,raw.corner_list(r),d,t)
        except ValueError:
            continue
        log=dict(d=job.d,previous=job.original_d,loss=job.deficit,
                 packs=len(job.plan.packs))
        if logs is not None:
            logs.append(log)
        ans,w=job.trial(k+job.deficit,log)
        if ans=="NO":
            return ans,None
        if ans=="YES":
            out=r.lift(w)
            assert not raw.values(rows,raw.point(N,out))
            return ans,out
    return "OPEN",None
