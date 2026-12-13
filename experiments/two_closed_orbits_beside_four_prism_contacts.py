"""All markers on a single exceptional triangle with four closed contacts.

The two closed endpoints use the same suffix distribution. Eliminate the
unknown reference partition by comparing both empty and full deletions.
"""
from collections import Counter
from itertools import product
from math import isqrt

from four_closed_orbits_at_one_measured_prism_triangle import (
    FourContacts,MarkerBounds,PathGeometry,members)
from one_inactive_distribution_at_five_closed_prism_contacts import (
    D,F,JointRatios,MixedTap,R,extreme,outward)

L,U = F(63,1000),F(738,1000)
T = F(9,4)
SLOPE = T*T
INTERCEPT = F(461,1000)
SCALE = 1<<18
DEPTH = 16
WIDTH = (T-1)**2/(SLOPE-1-2*INTERCEPT)
SOLO = F(1,4-1-F(123,124))


def spread(h):
    return F(31,4) if h==4 else F(14,3)


def certificate():
    # Weitz polygon with five remaining neighbors. Allow depth rounding.
    a,b = F(1,32),F(1)
    for _ in range(DEPTH):
        a,b = outward((1+b)**-5,(1+a)**-5)
    e = F(sum(5**j for j in range(DEPTH+1)),D)
    assert a>=L and b<=U
    assert U/L-b/a>=32*e*(1+b/a)
    assert (1+U)/(1+L)-(1+b)/(1+a)>=e*(1+(1+b)/(1+a))
    for h in range(5):
        # The square roots lie in [1/4,4]. Include both rounding directions.
        assert R**h*((SCALE+4)/(F(SCALE)-4))**2<spread(h)
    # Under either normalized mixture, the density ratio t lies in [s,Ks].
    # Bound U_i-C*t*L_i at s and Ks at all attainable polygon corners.
    for h in [3,4]:
        k = spread(h)
        corners = [(F(1,32),U/(32*L)),(L,U),(2*(1+L)/(1+U)-1,F(1))]
        if h<4:
            corners.insert(0,(F(0),F(0)))
        for i,(x,u) in enumerate(corners):
            assert u-SLOPE*x<=INTERCEPT
            for y,v in corners[:i]:
                a = SLOPE*k*(x-y)
                b = INTERCEPT*(k-1)-k*u+v-SLOPE*x+SLOPE*k*y
                c = u-v
                assert a>0 and c>0 and b**2<=4*a*c
    assert WIDTH/2+F(2,4096)<F(2493,10000)
    assert SOLO/2+F(2,4096)<F(2495,10000)


def interval_root(x,up):
    """Fixed dyadic outward approximation to a positive square root."""
    t = isqrt(x.numerator*SCALE**2//x.denominator)
    return F(t+int(up and t*t<x*SCALE**2),SCALE)


def endpoint(ratios,v,gone):
    if v in gone:
        return F(0),F(0)
    assert len(ratios.adj[v]-gone)<=5
    for depth in range(1,DEPTH+1):
        a,b = ratios.root(v,set(gone),depth)
        a = max(a,F(1,32))
        if b*L<=a*U and (1+b)*(1+L)<=(1+a)*(1+U):
            ratios.stats["endpoint_depth"] = max(depth,ratios.stats["endpoint_depth"])
            return a,b
    raise AssertionError("endpoint exceeds Weitz polygon")


def compare(ratios,contacts,ports,weights):
    # Port deletion is common to every key. The remaining contacts are
    # precisely those that may change its both-vacant weight.
    end = frozenset(ports)
    all_off = end | contacts
    h = len(all_off-end)
    if not weights or len(weights)>16 or h>4:
        raise ValueError("no keys or too many contacts")
    bounds = {}
    for f in weights:
        d = f|end
        l,u = ratios.ratio(d,end)
        a,b = ratios.ratio(d,all_off)
        left,right = interval_root(l*a,False),interval_root(u*b,True)
        assert left>0 and right**2<=spread(h)*left**2
        bounds[f] = l,u,left,right
    exact = all(l==u for l,u,_,_ in bounds.values())
    low,high = [],[]
    for f,n in weights.items():
        l,u,x,y = bounds[f]
        # Avoid the common square root if every empty-reference ratio is exact.
        if exact:
            x,y = l,u
        if len(ports)==2:
            (p,q),(r,s) = [endpoint(ratios,j,f|(end-{j})) for j in ports]
            a,b = p+r,q+s
        else:
            j, = ports
            if j in f:
                a = b = F(0)
            else:
                p,q = ratios.vacancy(j,set(f))
                a,b = max(F(1,64),1/q-1),1/p-1
                assert F(1,64)<=a<=b<=1
        low.append((a,n*x,n*y))
        high.append((b,n*x,n*y))
    m,_ = extreme(0,low,False)
    n,_ = extreme(0,high,True)
    if len(ports)==2:
        assert n-1<=2*INTERCEPT+SLOPE*(m-1) and 1/m-1/n<=WIDTH
    else:
        assert n-1<=F(123,124)+4*(m-1) and 1/m-1/n<=SOLO
    return 1/n,1/m


class ClosedMarker(PathGeometry):
    def __init__(self,triples,marker):
        super().__init__(triples,marker)
        self.contacts = frozenset(j for _,j in self.delete if not self.disabled>>j&1)
        if len(self.breaks)!=1 or len(self.contacts)>4:
            raise ValueError("expected one exceptional triangle and at most four contacts")
        self.ratios = JointRatios({i:set(members(row)) for i,row in enumerate(self.adj)
                                   if not self.disabled>>i&1})
        u,mode = self.data.mark
        a,b = self.data.require[u]
        if u in self.owner and mode in (1,2):
            ports = [self.owner[u]]
        elif u in self.fixed and a in self.owner and b in self.owner and mode in (0,1):
            ports = [self.owner[a],self.owner[b]]
        else:
            raise ValueError("expected a closed marker")
        self.ports = tuple(t for t in ports if not self.disabled>>t&1)
        if not self.ports:
            raise ValueError("all marked orbits are disabled")
        if len(self.ports)==2:
            x,y = self.ports
            assert y in self.ratios.adj[x]
        # Pin every marked orbit vacant during suffix enumeration.
        self.keys = Counter()
        for bit,_,on,_,lo,hi in self.rectangles():
            if on:
                continue
            assert bit==int(mode==1)
            for suffix in product(*(range(i,j+1) for i,j in zip(lo,hi))):
                mask = self.blocked(suffix)
                if mask is not None:
                    self.keys[frozenset(members(mask & ~self.disabled))]+=1
        self.absence = lo,hi = compare(self.ratios,self.contacts,self.ports,self.keys)
        self.interval = self.absence if mode==1 else (1-hi,1-lo)

    def coin(self,model):
        if self.source!=tuple(model.triples) or self.marker!=model.marker:
            raise ValueError("wrong labelled input")
        b = MarkerBounds("closed",(),(),(F(0),F(1)),self.interval,len(self.source)//9)
        coin = b.coin(model)
        assert coin.error<F(1,4)
        return coin


def all_markers(triples,marker):
    """Dispatch one supplied label. The input promise is checked for all arms."""
    g = PathGeometry(triples,marker)
    if len(g.breaks)!=1 or len({j for _,j in g.delete if not g.disabled>>j&1})>4:
        raise ValueError("expected one exceptional triangle and at most four contacts")
    i,k = g.data.mark
    live = lambda v:v in g.owner and not g.disabled>>g.owner[v]&1
    if live(i) and k in (1,2):
        return ClosedMarker(g.source,marker)
    if i in g.fixed and k in (0,1):
        x,y = g.data.require[i]
        if live(x) or live(y):
            if x in g.loc or y in g.loc:
                return MixedTap(g.source,marker)
            return ClosedMarker(g.source,marker)
    return FourContacts(g.source,marker)


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model = ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return all_markers(model.triples,model.marker).coin(model).draw(rng)
