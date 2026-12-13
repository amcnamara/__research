"""Both endpoints live in the closed graph. Up to five surviving path contacts.

The old polygon still bounds every unit child. Two extra levels constrain
the parent's possible corners. Use one weight per key for both endpoints.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from two_closed_orbits_beside_four_prism_contacts import (
    ClosedMarker,JointRatios,L,PathGeometry,R,SCALE,U,endpoint,extreme,
    interval_root,members)

S = U/L
Q = (1+U)/(1+L)
T = F(11,5)
A = T*T
DELTA = F(19,20)
WIDTH = (T-1)**2/(A-1-DELTA)


def spread(h):
    return F(62,5) if h==5 else F(15,2) if h==4 else F(23,5)


def hull(h):
    """Upper convex chain of the line bounds for the sum, with allowed pins."""
    a = (F(171,100)-Q)/(Q-F(4,5))
    pts = [(F(1,32),F(7,32)),(S/224,S*S/224),(L,U),
           (a,Q*(1+a)-1),(F(29,80),F(1))]
    totals = [(2*x,2*u) for x,u in pts]
    if h==4:  # at most one endpoint can be forced
        totals.extend(pts)
    if h<=3:  # allow both forced
        totals.append((F(0),F(0)))
    out = []
    for x,u in sorted(totals):
        while len(out)>=2:
            (l,p),(r,q) = out[-2:]
            if (q-p)*(x-r)>(u-q)*(r-l):
                break
            out.pop()
        out.append((x,u))
    return out


def certificate():
    # Check the two one-dimensional inequalities on closed rational tiles.
    assert S==F(82,7)
    for j in range(512):
        a,b = F(j,512),F(j+1,512)
        assert (S*b/(1+(S-1)*b))**5<=F(4,5)*a**5+F(71,100)
        assert (1+b**5)**2<=F(59,20)*(1+(a/(S-(S-1)*a))**5)
    assert F(59,20)**5<=224
    assert S/224>L/2 and F(1,32)<S/224<L
    # Outward rounding at both geometric references.
    for h in range(6):
        assert R**h*(F(SCALE+8,SCALE-8))**2<spread(h)
    counts = []
    for h in (3,4,5):
        pts = hull(h)
        k = spread(h)
        tests = Counter()
        for i,(x,u) in enumerate(pts):
            assert u-A*x<=DELTA
            for y,v in pts[:i]:
                a = A*k*(x-y)
                b = DELTA*(k-1)-k*u+v-A*x+A*k*y
                c = u-v
                assert a>0 and c>0 and (b>=0 or b*b<=4*a*c)
                tests["positive" if b>=0 else "discriminant"]+=1
        counts.append((len(pts),dict(tests)))
    assert WIDTH==F(144,289) and WIDTH/2+F(2,4096)<F(2497,10000)
    return counts


def stronger(l,u):
    return u<=224*l*l and u<=F(4,5)*l+F(71,100)


def unit(ratios,v,gone):
    """All unforced calls are made with the other endpoint removed."""
    if v in gone:
        return F(0),F(0)
    old = endpoint(ratios,v,gone)
    if stronger(*old):
        return old

    def refine(w,deleted,depth,prior):
        if depth==0 or prior[0]==prior[1]:
            return prior
        earlier = set(deleted)|{w}
        x = y = F(1)
        for j in sorted(ratios.adj[w]-deleted):
            a,b = refine(j,earlier,depth-1,endpoint(ratios,j,earlier))
            x /= 1+b
            y /= 1+a
            earlier.add(j)
        result = max(x,prior[0]),min(y,prior[1])
        assert result[0]<=result[1]
        return result

    ratios.stats['refined']+=1
    out = refine(v,gone,2,old)
    assert stronger(*out)
    return out


def compare(ratios,contacts,ports,weights):
    end = frozenset(ports)
    if (len(end)!=2 or len(contacts)>5 or not weights or len(weights)>32
            or any(not f<=contacts or n<=0 for f,n in weights.items())):
        raise ValueError("need two endpoints and a positive list of five-contact keys")
    h = len(contacts-end)
    bounds = {}
    for f in weights:
        d = f|end
        # b/Z(empty), Z(all)/b after removing the two marked endpoints.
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
        (a,b),(c,d) = [unit(ratios,j,f|(end-{j})) for j in ports]
        low.append((a+c,n*x,n*y))
        high.append((b+d,n*x,n*y))
    m,_ = extreme(0,low,False)
    n,_ = extreme(0,high,True)
    assert 1<=m<=n and n-1<=A*(m-1)+DELTA
    assert 1/m-1/n<=WIDTH
    return 1/n,1/m


class FiveClosed(ClosedMarker):
    """Keep the signed coin. Recognize the two-live-closed-target case only."""
    def __init__(self,triples,marker):
        PathGeometry.__init__(self,triples,marker)
        self.contacts = frozenset(i for _,i in self.delete if not self.disabled>>i&1)
        if len(self.breaks)!=1 or len(self.contacts)>5:
            raise ValueError("expected one exceptional triangle and at most five contacts")
        u,mode = self.data.mark
        if u not in self.fixed or mode==2 or not all(v in self.owner for v in self.data.require[u]):
            raise ValueError("expected two closed targets at the marked fixed flag")
        self.ports = tuple(self.owner[v] for v in self.data.require[u])
        if any(self.disabled>>v&1 for v in self.ports):
            raise ValueError("a marked orbit is disabled")
        self.ratios = JointRatios({i:set(members(row)) for i,row in enumerate(self.adj)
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
        self.absence = l,u = compare(self.ratios,self.contacts,self.ports,self.keys)
        self.interval = self.absence if mode==1 else (1-u,1-l)


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model = ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return FiveClosed(model.triples,model.marker).coin(model).draw(rng)
