"""Joint absence at a mixed contact. One common inactive mass in two sums."""
from fractions import Fraction as F
from math import prod

from four_closed_orbits_at_one_measured_prism_triangle import Ratios
from reading_a_path_and_a_closed_orbit_at_the_same_prism_marker import MixedTap

DEPTH = 13
D = 10**24
R = F(16522,10000)
T = F(273,100)
K = T*T
DELTA = F(433,1000)
WIDTH = F(99,199)


def outward(l,u):
    """Small exact trees are free of rounding. Each other endpoint loses <1/D."""
    assert 0<=l<=u<=1
    if l.denominator>D:
        l = F(l.numerator*D//l.denominator,D)
    if u.denominator>D:
        u = F(-(-u.numerator*D//u.denominator),D)
    return l,u


def certificate():
    """Regular tree power bound. Use a tangent at z^7 and one at 1."""
    a,b = F(1,32),F(1)
    for _ in range(DEPTH-1):
        a,b = outward((1+b)**-5,(1+a)**-5)
    # Need an upper bound on child-level r. The outward pair above only
    # gives a lower bound. Each endpoint errs by at most nodes/D.
    err = F(sum(5**i for i in range(DEPTH)),D)
    x,y = a+err,b-err
    assert 0<x<y and 7*x*(1+y)<=y*(1+x)
    l,u = (1+b)**-6,(1+a)**-6
    assert 1<=7*K*l/u and K*(1+y)**-6<=(1+x)**-6
    e = 6*err+F(1,D)
    z = F(1092,1000)
    assert 1+6*u*z/7+(1+R)*e<=R and u/(7*z**6*l)<=R
    assert u-K*l+(1+K)*e<=DELTA
    assert R**4<=K and (T-1)**2/(K-1-DELTA)<WIDTH
    assert 1-(1-DELTA)/K**2<F(99,100)
    assert WIDTH/2+F(2,4096)<F(2493,10000)
    return l,u,e


class JointRatios(Ratios):
    """Adaptive radius. Keep the ordered-deletion convention at every vertex."""
    def root(self,v,gone,h):
        self.stats["nodes"] += 1
        if not h:
            return F(1,32),F(1)
        earlier = gone|{v}
        children = []
        for j in sorted(self.adj[v]-gone):
            children.append(self.root(j,earlier,h-1))
            earlier.add(j)
        return outward(prod((1/(1+b) for _,b in children),start=F(1)),
                       prod((1/(1+a) for a,_ in children),start=F(1)))

    def vacancy(self,v,gone):
        self.stats["roots"]+=1
        for h in range(1,DEPTH+1):
            l,u = self.root(v,gone,h)
            if 1+u<=R*(1+l) and u<=K*l+DELTA:
                self.stats["depth"] = max(h,self.stats["depth"])
                return 1/(1+u),1/(1+l)
        raise AssertionError("beyond the certified tree interval")


def extreme(m,rows,upper):
    """Optimize 1+(m+sum(w*q))/sum(w) in a box. Return attaining weights."""
    # A minimum uses high weights below the optimum odds threshold and
    # low weights above it. A maximum reverses the inequality.
    rows = sorted(rows,key=lambda t:t[0],reverse=upper)
    a = m+sum(l*q for q,l,u in rows)
    b = sum(l for q,l,u in rows)
    candidates = [(1+a/b,0)]
    for i,(q,l,u) in enumerate(rows,1):
        a += (u-l)*q
        b += u-l
        candidates.append((1+a/b,i))
    h,i = (max if upper else min)(candidates)
    return h,sum(u if j<i else l for j,(q,l,u) in enumerate(rows))


def enclosure(ratios,v,A,B,live):
    if not B or not live<=B or any(v not in d for d in A.keys()|B.keys()):
        raise ValueError("invalid vacancy base")
    # Scale by A when nonzero, or the all-off key's vacancy count.
    base = A or {frozenset([v]):1}
    m = int(bool(A))
    lower,upper = [],[]
    for d,n in B.items():
        lo = hi = F(0)
        for f,k in base.items():
            a,b = ratios.ratio(f,d)
            lo += a*k
            hi += b*k
        l,u = n/hi,n/lo
        assert 0<l<=u<=K*l
        p = q = F(0)
        if live[d]:
            a,b = ratios.vacancy(v,set(d)-{v})
            p,q = ((1/x-1)*live[d]/n for x in (b,a))
        assert 0<=p<=q<=1 and q<=K*p+DELTA
        lower.append((p,l,u))
        upper.append((q,l,u))
    a,x = extreme(m,lower,False)
    c,y = extreme(m,upper,True)
    d = K*y/x
    assert 1<=d<=K**2 and d*(c-2)<=K*(a-1)+DELTA-1
    assert 1<=a<=c and 1/a-1/c<=WIDTH
    return 1/c,1/a


class FiveContacts(MixedTap):
    contact_limit = 5
    engine = JointRatios
    refusal = "expected at most five contacts including a live marked orbit"

    def _bounds(self):
        return enclosure(self.ratios,self.orbit,self.active,self.vacant,self.live)


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model = ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return FiveContacts(model.triples,model.marker).coin(model).draw(rng)
