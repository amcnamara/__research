"""A three-layer interval on at most four different vacancy requirements.

The two sectors need not each have small relative uncertainty. Compare
one term directly with the whole opposite sector before summing.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product

from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import D,odds
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathGeometry,members
from two_route_marker_odds_without_counting_prism_completions import MarkerBounds

R = F(14483,8390)
K = R**4
WIDTH = (R**2-1)/(R**2+1)


class Ratios:
    def __init__(self,adj):
        if max(map(len,adj.values()),default=0)>6:
            raise ValueError("closed degree above six")
        self.adj = adj
        self.unit = dict.fromkeys(adj,F(1))
        self.stats = Counter()

        @cache
        def removed(keep,to_drop):
            # All names in keep are already absent on both sides.
            gone = set(keep)
            lo = hi = F(1)
            for v in sorted(to_drop):
                l,u = self.vacancy(v,gone)
                lo *= l
                hi *= u
                gone.add(v)
            return lo,hi
        self.removed = removed

    def vacancy(self,v,gone):
        self.stats['roots']+=1
        a = b = D
        earlier = gone|{v}
        for child in sorted(self.adj[v]-gone):
            low,high = odds(self.unit,self.adj,child,earlier,2)
            a,b = a*D//(D+high),(b*D+D+low-1)//(D+low)
            earlier.add(child)
        assert D==8192 and (D+b)*R.denominator<=R.numerator*(D+a)
        return F(D,D+b),F(D,D+a)

    def ratio(self,B,A):
        """Bounds on Z(G-B)/Z(G-A). Common names cost no uncertainty."""
        distance = len(A^B)
        self.stats['distance'] = max(self.stats['distance'],distance)
        self.stats['common'] = max(self.stats['common'],len(A&B))
        self.stats['pairs']+=1
        if distance>4:
            raise ValueError("more than four different vacancies across sectors")
        lo,hi = self.removed(A&B,B-A)
        low,high = self.removed(A&B,A-B)
        return lo/high,hi/low

    def sectors(self,zero,one):
        """Two Counters of frozensets with positive multiplicities. Return P(one)."""
        if not zero and not one:
            raise ValueError("empty input")
        if not zero or not one:
            return (F(bool(one)),)*2
        low = high = F(0)
        for A,a in one.items():
            lower = upper = F(0)
            for B,b in zero.items():
                l,u = self.ratio(B,A)
                lower += b*l
                upper += b*u
            low += a/upper
            high += a/lower
        assert 0<low<=high<=K*low
        l,u = low/(1+low),high/(1+high)
        assert u-l<=WIDTH
        return l,u


class FourContacts(PathGeometry):
    def __init__(self,triples,marker):
        super().__init__(triples,marker)
        if len(self.breaks)!=1:
            raise ValueError("need exactly one exceptional triangle")
        self.ratios = Ratios({i:set(members(mask)) for i,mask in enumerate(self.adj)
                              if not self.disabled>>i&1})
        masks = {}
        # Pin all five possible query states. For each successful row, setting
        # every other orbit vacant witnesses feasibility of this query state.
        for bit,active,on,off,lo,hi in self.rectangles():
            for lengths in product(*(range(x,y+1) for x,y in zip(lo,hi))):
                forbidden = self.blocked(lengths)
                if forbidden is None or forbidden&on:
                    continue
                key = active,lengths
                state = bit,frozenset(members(forbidden & ~self.disabled))
                if masks.setdefault(key,state)!=state:
                    raise ValueError("mark depends on a free closed assignment")
        self.terms = sectors = Counter(),Counter()
        for bit,mask in masks.values():
            sectors[bit][mask]+=1
        self.contacts = {i for _,i in self.delete if not self.disabled>>i&1}
        self.interval = self.ratios.sectors(*sectors)

    def coin(self,model):
        if self.source!=tuple(model.triples) or self.marker!=model.marker:
            raise ValueError("wrong measured join")
        b = MarkerBounds("paths",(),(),(F(0),F(1)),self.interval,len(self.source)//9)
        out = b.coin(model)
        assert out.error<F(1,4)
        return out


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model = ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return FourContacts(model.triples,model.marker).coin(model).draw(rng)
