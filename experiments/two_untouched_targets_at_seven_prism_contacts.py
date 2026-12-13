"""Bound the exposed pair at seven path contacts with both endpoints untouched."""
from fractions import Fraction as F
from math import isqrt

from joint_interval_for_two_untouched_prism_targets import (
    B,D,K,ODDS,S,SECOND,U,WIDTH,Z)
from six_contacts_with_an_untouched_closed_prism_endpoint import (
    Unit,Untouched,interval_root,ratio)


def depth_ok(l,u):
    for (a,b),(c,d) in zip(ODDS,ODDS[1:]):
        if a<=l<=c:
            p,q=1/(1+u),1/(1+l)
            return ((u-b)*(c-a)<=(d-b)*(l-a)
                    and q<=min(9*p-4,D*p+B,1-Z+Z*p,U+S*p,F(32,33)))
    return False


def both(rr,v,gone):
    """One interval at a time. The two uses of each endpoint share this interval."""
    assert v not in gone and len(rr.adj[v]-gone)<=5
    for depth in range(1,38):
        l,u=rr.root(v,set(gone),depth)
        if depth_ok(l,u):
            rr.stats["deepest"]=max(depth,rr.stats["deepest"])
            return l,u
    raise AssertionError("absent-neighbor endpoint outside the two extra caps")


def bounds(rr,contacts,f,v):
    """Reference with v forced absent, its neighbor free."""
    root=frozenset({v})
    l,u=rr.removed(root,f)
    p,q=rr.removed(root|f,contacts-f)
    x,y=interval_root(l/q,False),interval_root(u/p,True)
    assert F(1,12)<x<=y and y*y<=K*x*x
    return x,y


def geometric(x,y,up):
    """Outward round the square root without a floating-point conversion."""
    z=x*y*SECOND**2
    j=isqrt(z.numerator//z.denominator)
    return F(j+int(up and j*j<z),SECOND)


def compare(rr,contacts,ports,weights):
    v,w=ports
    if (v==w or w not in rr.adj[v] or len(contacts)>7 or not weights or len(weights)>128
            or any(n<=0 or not f<=contacts for f,n in weights.items())):
        raise ValueError("expected an adjacent pair and positive seven-contact weights")
    if v in contacts or w in contacts:
        raise ValueError("both targets must stay untouched")
    rows=[([],[]) for _ in range(3)]
    for f,n in weights.items():
        l,u=bounds(rr,contacts,f,w)
        r,t=bounds(rr,contacts,f,v)
        x=both(rr,v,f|{w})
        y=both(rr,w,f|{v})
        for k in (0,1):
            a,b=1+x[1-k],1+y[1-k]
            # k=0 seeks the minimum. The joint vacancy term is the
            # reference weight divided by a, b or their geometric mean.
            low,high=l/a,u/a
            lo,hi=r/b,t/b
            rows[0][k].append((1,a+b-1,n*low,n*high))
            rows[1][k].append((1,a+b-1,n*lo,n*hi))
            m=geometric(low,lo,False)
            M=geometric(high,hi,True)
            rows[2][k].append((1,a+b-1,n*m,n*M))
    choices=tuple((ratio(low,False),ratio(high,True)) for low,high in rows)
    assert all(0<l<=u<=1 and u-l<=WIDTH for l,u in choices)
    assert max(l for l,u in choices)<=min(u for l,u in choices)
    return choices


class BothFree(Untouched):
    """Compute the interval in either order and with geometric weights."""
    _limit,_limit_name,_unit=7,"seven",Unit

    def _evaluate(self):
        self.choices=compare(self.ratios,self.contacts,self.ports,self.keys)
        return max(l for l,u in self.choices),min(u for l,u in self.choices)


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model=ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return BothFree(model.triples,model.marker).coin(model).draw(rng)
