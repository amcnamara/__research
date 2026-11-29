"""Exact full native sampling on six-regular Walsh bases with a one-sided spectral gap."""

from fractions import Fraction as F
from functools import partial
from itertools import combinations
from math import comb
from random import SystemRandom

from bounded_activity_chart_choice import choose_chart, partition_bounds
from heat_bath_at_biased_equality_junctions import bernoulli
from rare_cut_search_for_walsh_phases import minimum_within
from sampling_the_bipartite_hadamard_source import (
    BipartiteHadamardLaw, bent_phases, named_assignments, power_sum, relative_edge)
from self_dual_phases_on_two_sided_walsh_expanders import TwoSidedHadamardLaw, decode_walsh_source


BACKGROUND = F(1,256)
PROXY_ENVELOPE = F(1,1 << 292)


class AlternatingChart(BipartiteHadamardLaw):
    """Keep exact weights at defects; give each untouched internal edge background 1/256."""
    component_envelope = PROXY_ENVELOPE

    def __init__(self,law,sides):
        self.n,self.edges,self.neighbors,self.ratio = law.n,law.edges,law.neighbors,law.ratio
        self.shores = tuple(sides)
        self.internal = tuple((u,v) for u,v,_,_ in law.edges if sides[u] == sides[v])

    def component_term(self,phase,vertices,words):
        touched = set(vertices)
        hits = sum(u in touched or v in touched for u,v in self.internal)
        return super().component_term(phase,vertices,words) * (1 << (8*hits))

    def singleton_profile(self,phase,v):
        within = sum(self.shores[u] == self.shores[v] for u in self.neighbors[v])
        return within,(phase[0]^phase[1]).bit_count()

    def activity(self,phase,component):
        if len(component) != 1:
            return super().activity(phase,component)
        v = next(iter(component))
        within,distance = self.singleton_profile(phase,v)
        across = len(self.neighbors[v])-within
        total = F(0)
        for differ in range(distance+1):
            for agree in range(33-distance):
                flips = differ+agree
                if flips in (0,32):
                    continue
                other_flips = distance-differ+agree
                first = relative_edge(self.ratio,4*abs(16-flips))
                other = relative_edge(self.ratio,4*abs(16-other_flips))
                count = comb(distance,differ)*comb(32-distance,agree)
                total += count*first**across*other**within
        return total*(1 << (8*within))/2

    def internal_ratio(self,phase):
        # The two shores have the same self-pairing magnitude by Walsh involution.
        return relative_edge(self.ratio,abs(power_sum(phase[0],phase[0])))/BACKGROUND


def ratio_coin(neighbors, numerator, denominator, prefactor, rng):
    """Bernoulli(prefactor * Xi_numerator / Xi_denominator), known to lie in [0,1]."""
    bits = prefix = 0
    previous_budget = -1
    while True:
        bits += 1
        prefix = 2*prefix+rng.randrange(2)
        budget = max(0,(bits+len(neighbors).bit_length()+4-90+63)//64)
        if budget != previous_budget:
            a,b = partition_bounds(neighbors,numerator,budget,fast_decay=True)
            c,d = partition_bounds(neighbors,denominator,budget,fast_decay=True)
            lower,upper = prefactor*a/d,min(F(1),prefactor*b/c)
            previous_budget = budget
        scale = 1 << bits
        if prefix+1 <= scale*lower:
            return True
        if prefix >= scale*upper:
            return False


def bad_edges(raw,edges):
    return sum(abs(power_sum(raw[u],raw[v])) != 64 for u,v,_,_ in edges)


class UpperGapHadamardLaw(TwoSidedHadamardLaw):
    decoder = staticmethod(partial(decode_walsh_source,two_sided=False))

    def __init__(self,clauses,decorated=False):
        super().__init__(clauses,decorated)
        self.alternating = tuple(phase for phase in bent_phases() if phase[0] != phase[1])

    def find_cut(self,budget):
        return minimum_within(self.neighbors,budget)

    def alternating_chart(self,sides):
        return AlternatingChart(self,sides)

    def bad_count(self,raw):
        return sum(abs(self.edge_score(u,v,raw[u],raw[v])) != 64 for u,v,_,_ in self.edges)

    def alternating_attempt(self,rng):
        budget = 0
        while rng.randrange(32) == 0:
            budget += 1
        if budget > len(self.edges):
            return None
        found = self.find_cut(budget)
        if found is None or found[0] != budget:
            return None
        chart = self.alternating_chart(found[1])
        phase = rng.choice(self.alternating)
        prefactor = F(16,31 << (3*budget))
        if budget == 0:
            take = bernoulli(prefactor,rng)
        else:
            take = ratio_coin(self.neighbors,partial(chart.activity,phase),
                              partial(self.activity,self.phases[0]),prefactor,rng)
        if not take:
            return None
        components = chart.gas(phase,rng)
        occupied = set().union(*components) if components else set()
        if 2*len(occupied) >= self.n:
            return None
        untouched = sum(u not in occupied and v not in occupied for u,v in chart.internal)
        if untouched and not bernoulli(chart.internal_ratio(phase)**untouched,rng):
            return None
        raw = chart.fill_chart(phase,components,rng)
        return raw if 16*self.bad_count(raw) < 3*self.n else None

    def residual_probability(self,raw):
        if self.majority(raw) is not None or 16*self.bad_count(raw) < 3*self.n:
            return F(0)
        return (1 << (185*self.n))*self.core_weight(raw)

    def draw_cores(self,rng=None):
        rng = SystemRandom() if rng is None else rng
        # The extra tickets share Xi of the first self-dual orbit.
        activities = [partial(self.activity,self.phase_for(orbit[0])) for orbit in self.orbits]
        extra = 2*len(self.alternating)
        sizes = list(map(len,self.orbits))
        weights = [sizes[0]+extra,*sizes[1:],F(1,1 << (154*self.n))]
        while True:
            group = choose_chart(self.neighbors,[*activities,lambda _:F(0)],weights,
                                 rng,fast_decay=True)
            if group == len(sizes):
                raw = tuple(rng.getrandbits(32) for _ in self.blocks)
                if bernoulli(self.residual_probability(raw),rng):
                    return raw
            else:
                label = rng.randrange(weights[group])
                if label >= sizes[group]:
                    raw = self.alternating_attempt(rng)
                    if raw is not None:
                        return raw
                else:
                    phase = self.phase_for(self.orbits[group][label])
                    components = self.gas(phase,rng)
                    if 2*sum(map(len,components)) < self.n:
                        return self.fill_chart(phase,components,rng)

    def partition_factors(self,epsilon):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected a positive relative tolerance at most one")
        n,s = self.n,len(self.clauses)
        fixed,alternate = len(self.phases),len(self.alternating)
        top = self.ratio**192*(1+self.ratio**64)**2
        factors = ((2,s+1+n),(self.base,s//4),(top,len(self.edges)))
        residual = F(1,1 << (154*n))
        discarded = F(448,1 << (145*n))
        if discarded+residual > epsilon/32:
            exact = sum(self.core_weight(x) for x in named_assignments(n))/(1 << n)
            return factors,(exact,exact)

        # For a small total activity, certify the count directly from the empty charts.
        # Every nonsymmetric empty chart on a nonbipartite host pays at least one bad edge.
        activity_bound = 2*448*n*PROXY_ENVELOPE
        if activity_bound+residual+alternate*F(1,1 << 990) <= epsilon/8:
            consistent = self.find_cut(0) is not None
            ground = F(fixed+alternate if consistent else fixed)
            extra = F(0) if consistent else alternate*F(1,1 << 990)
            return factors,(ground,ground+activity_bound+extra+residual)

        # Each omitted alternating chart costs at most 2^(-7k) times Xi_reference.
        limit = 0
        while alternate*F(1,1 << (7*(limit+1))) > epsilon/64:
            limit += 1
        found = self.find_cut(limit)
        precision = 0
        while n*F(1,1 << (90+64*precision)) > epsilon/(1 << 20):
            precision += 1
        low = high = F(0)
        for i,orbit in enumerate(self.orbits):
            a,b = partition_bounds(self.neighbors,partial(self.activity,self.phase_for(orbit[0])),
                                   precision,fast_decay=True)
            low += len(orbit)*a
            high += len(orbit)*b
            if i == 0:
                ref_upper = b
        if found is None:
            high += alternate*F(1,1 << (7*(limit+1)))*ref_upper
        else:
            _,sides = found
            chart = self.alternating_chart(sides)
            for phase in self.alternating:
                a,b = corrected_partition_bounds(chart,phase,precision)
                low += a
                high += b
        bounds = max(F(fixed),low-discarded),high+residual
        if bounds[1] > (1+epsilon)*bounds[0]:
            raise ArithmeticError("phase partition enclosures exceeded the certified width")
        return factors,bounds


def corrected_partition_bounds(chart,phase,budget):
    """Expand untouched-edge corrections by forbidding defect support at their endpoints."""
    k = len(chart.internal)
    if not k:
        return partition_bounds(chart.neighbors,partial(chart.activity,phase),
                                budget,fast_decay=True)
    factor = chart.internal_ratio(phase)-1
    low = high = F(0)
    for size in range(k+1):
        coefficient = BACKGROUND**k*factor**size
        for chosen in combinations(chart.internal,size):
            fixed = {v for edge in chosen for v in edge}
            def allowed(component):
                return F(0) if component & fixed else chart.activity(phase,component)
            a,b = partition_bounds(chart.neighbors,allowed,budget,fast_decay=True)
            if coefficient < 0:
                a,b = b,a
            low += coefficient*a
            high += coefficient*b
    return max(F(0),low),max(F(0),high)
