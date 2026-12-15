"""Exact quadratic order, any total rank loss. All rows belong to the reader.

The input has one vector per paired scope, plus its two quadratic names.
A row lift always retains the old rows, and never alters those names.
"""
from itertools import combinations
from math import comb

from obtaining_exact_parity_parts_at_one_lost_dimension import (
    bits, coordinates, factors, labels, union,
)
from charging_one_hidden_corner_per_missing_product import Supplemented, raw


def rank(V):
    return len(raw.Span(V).basis)


def price(V,L,parts):
    assert sorted(i for g in parts for i in g)==list(range(len(V)))
    return (max((len(union(L,g)) for g in parts),default=0),
            sum(rank(V[i] for i in g) for g in parts)-rank(V))


def projection(L):
    ids={}
    return [sum(1<<ids.setdefault(b,len(ids)) for b in row) for row in L]


def long_rows(W,h,t,p):
    """3033's restricted-coordinate trials. p has >2ht basis positions."""
    for b in list(bits(p))[:2*h*t+1]:
        yield sum(1<<j for j,w in enumerate(W) if w&b and w.bit_count()>h)


def flats(V,L,C,W,d,h):
    """Grow a basis through C[0], then close it. Restrict one ambient row."""
    first,*others=C
    for size in range(1,min(h,len(C))+1):
        for rest in combinations(others,size-1):
            basis=(first,)+rest
            if len(union(L,basis))>d:
                continue
            U=raw.Span(V[i] for i in basis)
            if len(U.basis)!=size:
                continue
            J=sum(1<<i for i in C if not U.residue(V[i]))
            assert all(L[i]<=union(L,basis) for i in C if J>>i&1)
            for j in C:
                # One fundamental dependency crosses this proper flat.
                q=W[j]&(~J if J>>j&1 else J)
                if q:
                    b=q&-q
                    yield sum(1<<i for i in C if J>>i&1 and W[i]&b)
                    break
            else:
                raise AssertionError("no crossing in a direct component")


def recover(V,L,d,t,stats=None,*,products=False):
    """Return a partition or None, not a satisfiability verdict.

    Use products=True only for original paired parity gates. Otherwise
    the budget h comes solely from the given incidence projection.
    """
    if len(V)!=len(L) or not all(V) or min(d,t)<0:
        raise ValueError("invalid input")
    L=[frozenset(x) for x in L]
    if any(len(x)!=2 for x in L) or len(set(L))!=len(L):
        raise ValueError("need distinct quadratic pairs")
    if d<2:
        return [] if not V else None
    M=projection(L)
    r=rank(V)
    if rank((v<<(2*len(L)))|m for v,m in zip(V,M))!=r:
        raise ValueError("quadratic incidence must be a row projection")
    h=min(comb(d,2),d-1+r-rank(M))
    if products:
        h=min(h,2*d+1)
    # h is charged once, on the original columns.  A successful path
    # preserves every promised local rank while the whole rank grows.
    t=min(t,len(V)-r)
    if stats is None:
        stats={}
    stats.update(h=h,nodes=0,long=0,flat=0,maxdepth=0,retry=0)
    selected=[]

    def solve(A,s):
        stats['nodes']+=1
        stats['maxdepth']=max(stats['maxdepth'],t-s)
        parts=factors(A)
        large=[C for C in parts if len(union(L,C))>d]
        if not large:
            return parts
        if len(large)>s:
            return None
        C=max(large,key=len)
        W=coordinates(A)
        p=max((W[i] for i in C),key=int.bit_count)
        if p.bit_count()>2*h*s:
            method='long'
            rows=long_rows(W,h,s,p)
        else:
            if len(union(L,C))>d*(s+2*h*s*s):
                return None
            method='flat'
            rows=flats(A,L,C,W,d,h)
        used=set()
        for row in rows:
            if row in used:
                continue
            used.add(row)
            stats[method]+=1
            T=[2*v+((row>>j)&1) for j,v in enumerate(A)]
            assert rank(T)==rank(A)+1
            ans=yield (T,s-1)
            if ans is not None:
                assert price(A,L,ans)[1]<=s
                selected.append((method,row))
                return ans
            stats['retry']+=1
        return None

    # Use an explicit stack even on instances with a very large t.
    stack=[solve(V,t)]
    answer=None
    while stack:
        try:
            child=stack[-1].send(answer)
            stack.append(solve(*child))
            answer=None
        except StopIteration as done:
            stack.pop()
            answer=done.value
    if answer is not None:
        stats['lifts']=tuple(reversed(selected))
        D,loss=price(V,L,answer)
        assert D<=d and loss<=t
    return answer


class Exact(Supplemented):
    def __init__(self,n,H,d,t):
        super().__init__(n,H)
        G=[g for gates in self.gates.values() for g in gates]
        V=[raw.multiply(n,2*i+1-b,2*(u|v)+e) for i,b,u,v,e in G]
        L=[labels(g) for g in G]
        self.stats={}
        parts=recover(V,L,d,t,self.stats,products=True)
        if parts is None:
            raise ValueError("outside exact bounds")
        self.d,self.deficit=price(V,L,parts)
        self.gates={a:[G[j] for j in C] for a,C in enumerate(parts)}
        self.blocks={a:0 for a in self.gates}
        for a,C in self.gates.items():
            for i,b,u,v,e in C:
                self.blocks[a]|=i|u|v


def public(N,rows,k,d,t,logs=None):
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job=Exact(r.chart.n,raw.corner_list(r),d,t)
        except ValueError:
            continue
        log=dict(order=job.d,loss=job.deficit,recovery=job.stats)
        if logs is not None:
            logs.append(log)
        a,w=job.trial(k+job.deficit,log)
        if a=="YES":
            out=r.lift(w)
            assert not raw.values(rows,raw.point(N,out))
            return a,out
        if a=="NO":
            return a,None
    return "OPEN",None
