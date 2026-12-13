"""Read simultaneous absence at a path/closed-orbit contact.

All ratios have a common removed orbit. Some inactive suffixes already
force it vacant. Their weight counts in B, with zero contribution to C.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from four_closed_orbits_at_one_measured_prism_triangle import (
    MarkerBounds,PathGeometry,R,Ratios,members)

K = R**3
T = F(227,100)
H = T*T-1-F(6,7)
WIDTH = (T-1)**2/H


def quotient(ratios,sources,base):
    """One normalized mass estimate per source. Both lists use positive weights."""
    for a,m in sources.items():
        lo = hi = F(0)
        for b,k in base.items():
            l,u = ratios.ratio(b,a)
            lo += k*l
            hi += k*u
        assert 0<lo<=hi<=K*lo
        yield a,m/hi,m/lo


def estimate(ratios,v,A,B,live):
    """A: active, B: inactive and v vacant, live: part of B admitting v.

    Each key D of A, B, live deletes v and every other blocked orbit.
    """
    if not B or not live<=B or any(v not in d for d in A.keys()|B.keys()):
        raise ValueError("vacancy base must contain v and the default")
    x = z = F(0)
    for _,l,u in quotient(ratios,A,B):
        x += l
        z += u
    y = high = ref = F(0)
    for d,l,u in quotient(ratios,live,B):
        a,b = ratios.vacancy(v,set(d)-{v})
        # Convert vacancy endpoints to increasing occupied odds.
        lo,hi = 1/b-1,1/a-1
        assert 0<=lo<=hi<=1 and 1+hi<=R*(1+lo)
        y += l*lo
        high += u*hi
        ref += u*lo
    # Every inactive row not in live contributes zero. The sum of all
    # true normalized shares, including those zeros, is exactly one.
    t = min(F(1),high,R-1+R*ref)
    assert 0<=y<=t<=F(6,7)+K*y and 0<=x<=z<=K*x
    a,c = 1+x+y,1+z+t
    assert c<=T*T*a-H and 1/a-1/c<=WIDTH
    return (x,z),(y,t),(1/c,1/a)


class MixedTap(PathGeometry):
    contact_limit = 4
    engine = Ratios
    refusal = "expected at most four contacts including a live marked orbit"

    def __init__(self,triples,marker):
        super().__init__(triples,marker)
        if len(self.breaks)!=1:
            raise ValueError("exactly one exceptional triangle needed")
        u,kind = self.data.mark
        if u not in self.fixed or kind==2:
            raise ValueError("expected absence or singleton at a fixed flag")
        p,q = self.data.require[u]
        if p in self.owner:
            p,q = q,p
        if p not in self.loc or q not in self.owner:
            raise ValueError("need one moving path and one closed orbit")
        self.position = i,h = self.loc[p]
        self.orbit = v = self.owner[q]
        self.contacts = {j for _,j in self.delete if not self.disabled>>j&1}
        if v not in self.contacts or len(self.contacts)>self.contact_limit:
            raise ValueError(self.refusal)
        self.ratios = self.engine({j:set(members(row)) for j,row in enumerate(self.adj)
                                   if not self.disabled>>j&1})
        self.active = A = Counter()
        self.vacant = B = Counter()
        self.live = live = Counter()
        # Of the five local states only 000,010,001 are possible here.
        # With the orbit pinned vacant there is exactly one row per key.
        for bit,setting,on,off,low,high in self.rectangles():
            if on:
                continue
            for suffix in product(*(range(a,b+1) for a,b in zip(low,high))):
                blocked = self.blocked(suffix)
                if blocked is None:
                    continue
                d = frozenset(members(blocked & ~self.disabled))|{v}
                active = suffix[i]>=h
                assert bit==int(active!=(kind==1))
                if active:
                    assert blocked>>v&1
                    A[d]+=1
                else:
                    B[d]+=1
                    if not blocked>>v&1:
                        live[d]+=1
        self.absence = self._bounds()
        l,r = self.absence
        self.interval = (l,r) if kind==1 else (1-r,1-l)

    def _bounds(self):
        self.x,self.y,interval = estimate(self.ratios,self.orbit,self.active,
                                         self.vacant,self.live)
        return interval

    def coin(self,model):
        if self.source!=tuple(model.triples) or self.marker!=model.marker:
            raise ValueError("different received mark")
        b = MarkerBounds("mixed",(),(),(F(0),F(1)),self.interval,len(self.source)//9)
        coin = b.coin(model)
        assert coin.error<F(1,4)
        return coin


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model = ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return MixedTap(model.triples,model.marker).coin(model).draw(rng)
