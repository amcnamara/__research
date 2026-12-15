"""A Boolean choice per selected class of signed pair indicators.

The physical input is the dimension and the mixed quadratic rows. The
remaining API also allows pins on a specific old paired reading.
"""
from collections import defaultdict
from itertools import product

from one_rank_dimension_on_graphic_parity_names import columns, raw
from bisecting_the_residual_implications_of_hidden_parity_gates import (
    literal, closure, forced, opposite, site,
)


def choose(edges,cap):
    """Cover an uncovered edge by choosing either end. Loops allowed."""
    stack=[(edges,())]
    while stack:
        edges,path=stack.pop()
        if not edges:
            return path
        if len(path)>=cap:
            continue
        for k in set(min(edges)):
            stack.append(({e for e in edges if k not in e},path+(k,)))
    return None


def satisfy(terms,values,f,v):
    arcs=set()
    units=sum(1<<(2*j+int(bool((1<<j)&v))) for j in raw.bits(f))
    for c,b in values.items():
        for i,j in terms[c]:
            if b:
                units|=(1<<i)|(1<<j)
            else:
                arcs.add((i,j^1))
                arcs.add((j,i^1))
    reach=closure(arcs,units)
    out=forced(reach,units)
    if out is None:
        return None
    # Pick any as-yet unassigned literal and include its consequences.
    for i,children in reach.items():
        if (out|opposite(out))>>i&1:
            continue
        assert not children&opposite(out)
        out|=children
    assert not out&opposite(out)
    return sum(site(j) for j in raw.bits(out) if j&1)


class PairClasses:
    def __init__(self,n,H):
        self.n=n
        self.H=tuple(H)
        V,L=columns(n,self.H)
        Q=raw.Span(V)
        self.terms=defaultdict(set)
        self.edges=set()
        for i,arms in raw.links(n,self.H).items():
            for b,arm in enumerate(arms):
                for g in arm:
                    u,v=[1<<j for j in raw.bits(g>>1)]
                    e=g&1
                    ends=[]
                    for c in (0,1):
                        key=Q.residue(raw.multiply(n,2*i+1-b,2*u+1-c))
                        assert key==Q.residue(raw.multiply(n,2*i+1-b,2*v+1-(c^e)))
                        for j,d in ((u,c),(v,c^e)):
                            self.terms[key].add(tuple(sorted((literal(i,b),literal(j,d)))))
                        ends.append(key)
                    self.edges.add(tuple(sorted(ends)))
        self.cold=set()
        for k,T in self.terms.items():
            bits={i for pair in T for i in pair}
            if not k or any(i^1 in bits for i in bits):
                self.cold.add(k)
        self.left={e for e in self.edges if self.cold.isdisjoint(e)}

    def solve(self,cap=0,*,f=0,v=0,log=None):
        if cap<0 or v&~f or f<0 or f>>self.n:
            raise ValueError("invalid cap or old pins")
        pick=choose(self.left,cap)
        if log is not None:
            log.update(classes=len(self.terms),cold=len(self.cold),left=len(self.left),
                       choice=None if pick is None else len(pick),trials=0)
        if pick is None:
            return "OPEN",None
        values={c:0 for c in self.cold}
        for y in product((0,1),repeat=len(pick)):
            if log is not None:
                log["trials"]+=1
            values.update(zip(pick,y))
            word=satisfy(self.terms,values,f,v)
            if word is not None:
                assert word&f==v and all(s&word!=b for s,b in self.H)
                return "YES",word
        return "NO",None


def public(N,rows,cap=0,logs=None):
    for view in raw.presentations(raw.recover(N,rows)):
        try:
            job=PairClasses(view.chart.n,raw.corner_list(view))
        except ValueError:
            continue
        log={}
        ans,w=job.solve(cap,log=log)
        if logs is not None:
            logs.append(log)
        if ans=="NO":
            return ans,None
        if ans=="YES":
            out=view.lift(w)
            assert not raw.values(rows,raw.point(N,out))
            return ans,out
    return "OPEN",None
