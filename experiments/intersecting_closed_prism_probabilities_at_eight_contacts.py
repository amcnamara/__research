"""Both targets missed by eight contacts between paths and closed orbits.

Keep the same compatible suffixes, once priced with both endpoints absent,
once with both free. Use both probability intervals, without relating their
normalization constants.
"""
from fractions import Fraction as F

from six_contacts_with_an_untouched_closed_prism_endpoint import (
    Untouched,interval_root,ratio)
from two_untouched_targets_at_seven_prism_contacts import both

K=F(16311,10000)**8
WIDTH=F(4998,10000)
SWITCH=F(89,100)


def mass(rr,f,contacts,gone):
    x,y=rr.removed(gone,f)
    if f==contacts:
        a=b=F(1)
    else:
        a,b=rr.removed(gone|f,contacts-f)
    lo=interval_root(x/b,False)
    hi=interval_root(y/a,True)
    assert 0<lo<=hi and hi**2<=K*lo**2
    return lo,hi


def intervals(rr,contacts,ports,keys):
    v,w=ports
    if (v==w or v not in rr.adj[w] or {v,w}&contacts or len(contacts)>8
            or not keys or any(n<=0 or not f<=contacts for f,n in keys.items())):
        raise ValueError("expected positive keys, at most eight contacts and both missed")
    vacant=[[],[]]
    total=[[],[]]
    for f,n in keys.items():
        l,u=both(rr,v,f|{w})
        a,b=both(rr,w,f|{v})
        x,y=mass(rr,f,contacts,frozenset(ports))
        z,t=mass(rr,f,contacts,frozenset())
        for i,d in enumerate([1+u+b,1+l+a]):
            vacant[i].append((F(1),d,n*x,n*y))
            total[i].append((1/d,F(1),n*z,n*t))
    return tuple((ratio(low,False),ratio(high,True))
                 for low,high in (vacant,total))


class Missed(Untouched):
    _limit,_limit_name=8,"eight"

    def _evaluate(self):
        self.choices=intervals(self.ratios,self.contacts,self.ports,self.keys)
        lo=max(a for a,b in self.choices)
        hi=min(b for a,b in self.choices)
        assert 0<lo<=hi<=1 and hi-lo<=WIDTH
        return lo,hi


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model=ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return Missed(model.triples,model.marker).coin(model).draw(rng)
