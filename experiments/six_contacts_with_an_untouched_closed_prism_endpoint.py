"""Control the joint vacancy of adjacent closed targets; at least one is untouched.

Reference weights leave the untouched endpoint free. Every key uses the
same denominator for its vacancy contribution and its two alternatives.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from four_closed_orbits_at_one_measured_prism_triangle import Ratios
from two_closed_orbits_beside_four_prism_contacts import (
    ClosedMarker,PathGeometry,interval_root,members)
from vacancy_intervals_with_an_untouched_prism_endpoint import (
    B,B1,D,DEPTH,R,S1,WIDTH,YC,Z,spread)


def upper_chain(corners):
    """Increasing concave bound, stopping at the first odds-one upper bound."""
    top = {}
    for x,y in corners:
        top[x] = max(y,top.get(x,0))
    out = []
    for x,y in sorted(top.items()):
        while len(out)>=2:
            (l,p),(r,q) = out[-2:]
            if (q-p)*(x-r)>(y-q)*(r-l):
                break
            out.pop()
        out.append((x,y))
        if y==1:
            break
    return out


HULL=upper_chain(YC)


def fit(x,y):
    for (a,b),(c,d) in zip(HULL,HULL[1:]):
        if a<=x<=c:
            return (y-b)*(c-a)<=(d-b)*(x-a)
    return HULL[-1][0]<=x and y<=1


class Unit(Ratios):
    def root(self,v,gone,depth):
        self.stats['visits']+=1
        if not depth:
            assert len(self.adj[v]-gone)<=5
            return F(1,32),F(1)
        earlier = gone|{v}
        a = b = F(1)
        for child in sorted(self.adj[v]-gone):
            x,y = self.root(child,earlier,depth-1)
            a /= 1+y
            b /= 1+x
            earlier.add(child)
        return a,b

    def probe(self,v,gone,kind):
        self.stats[kind]+=1
        if kind=='other' and v in gone:
            return F(0),F(0)
        assert v not in gone and (kind=='contact' or len(self.adj[v]-gone)<=5)
        for depth in range(1,DEPTH+1):
            a,b = self.root(v,set(gone),depth)
            p,q = 1/(1+b),1/(1+a)
            if kind=='other':
                if fit(a,b):
                    out = a,b
                else:
                    continue
            elif kind=='free':
                if q>min(B+D*p,1-Z+Z*p,B1+S1*p,F(32,33)):
                    continue
                out = p,q
            elif kind=='contact':
                if q>R*p:
                    continue
                out = p,q
            else:
                raise ValueError("unknown vacancy role")
            self.stats[kind+'_depth'] = max(depth,self.stats[kind+'_depth'])
            return out
        raise AssertionError("unit interval outside the certified polygon")

    def vacancy(self,v,gone):
        return self.probe(v,gone,'contact')


def ratio(rows,high):
    """Extremize sum w*a / sum w*b with each w in its own positive interval."""
    num = sum(a*l for a,b,l,u in rows)
    den = sum(b*l for a,b,l,u in rows)
    best = num/den
    for a,b,l,u in sorted(rows,key=lambda r:r[0]/r[1],reverse=high):
        num += (u-l)*a
        den += (u-l)*b
        best = (max if high else min)(best,num/den)
    return best


def compare(ratios,contacts,ports,weights):
    if (len(set(ports))!=2 or len(contacts)>6 or not weights or len(weights)>64
            or any(not f<=contacts or n<=0 for f,n in weights.items())):
        raise ValueError("expected two endpoints and positive six-contact weights")
    v,w = sorted(ports,key=lambda j:j in contacts)
    if v in contacts or w not in ratios.adj[v]:
        raise ValueError("need an adjacent pair with at least one untouched endpoint")
    end = frozenset({w})
    h = len(contacts-end)
    bounds = {}
    for f in weights:
        d = f|end
        l,u = ratios.removed(end,d-end)
        p,q = ratios.removed(d,contacts-d)
        x,y = interval_root(l/q,False),interval_root(u/p,True)
        assert x>0 and y*y<=spread(h)*x*x
        bounds[f] = l,u,x,y
    exact = all(l==u for l,u,_,_ in bounds.values())
    low,high = [],[]
    for f,n in weights.items():
        l,u,x,y = bounds[f]
        if exact:
            x,y = l,u
        p,q = ratios.probe(v,f|end,'free')
        a,b = ratios.probe(w,f|{v},'other')
        low.append((p,1+p*b,n*x,n*y))
        high.append((q,1+q*a,n*x,n*y))
    lo,hi = ratio(low,False),ratio(high,True)
    assert 0<lo<=hi<=1 and hi-lo<=WIDTH
    return lo,hi


class Untouched(ClosedMarker):
    """Keep the signed coin. Recognize the two-live-closed-target case only."""
    _limit, _limit_name, _unit = 6, "six", Unit

    def _evaluate(self):
        return compare(self.ratios,self.contacts,self.ports,self.keys)

    def __init__(self,triples,marker):
        PathGeometry.__init__(self,triples,marker)
        self.contacts = frozenset(i for _,i in self.delete if not self.disabled>>i&1)
        if len(self.breaks)!=1 or len(self.contacts)>self._limit:
            raise ValueError("expected one exceptional triangle and at most "+self._limit_name+" contacts")
        u,mode = self.data.mark
        if u not in self.fixed or mode==2 or not all(v in self.owner for v in self.data.require[u]):
            raise ValueError("expected two closed targets at the marked fixed flag")
        self.ports = tuple(self.owner[v] for v in self.data.require[u])
        if any(self.disabled>>v&1 for v in self.ports):
            raise ValueError("a marked orbit is disabled")
        self.ratios = self._unit({i:set(members(row)) for i,row in enumerate(self.adj)
                                  if not self.disabled>>i&1})
        x,y = self.ports
        assert y in self.ratios.adj[x] and x!=y
        self.keys = Counter()
        for bit,_,on,_,lo,hi in self.rectangles():
            if on:
                continue
            assert bit==int(mode==1)
            for pos in product(*(range(i,j+1) for i,j in zip(lo,hi))):
                blocked = self.blocked(pos)
                if blocked is not None:
                    self.keys[frozenset(members(blocked & ~self.disabled))]+=1
        self.absence = l,u = self._evaluate()
        self.interval = self.absence if mode==1 else (1-u,1-l)


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model = ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return Untouched(model.triples,model.marker).coin(model).draw(rng)
