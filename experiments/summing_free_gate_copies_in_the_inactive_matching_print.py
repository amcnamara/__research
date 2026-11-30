"""Exact full sampling with partially pinned gate copies and a recognized product at zero defects."""

from collections import Counter
from fractions import Fraction
from functools import cached_property, lru_cache
from itertools import combinations
from math import prod
from random import SystemRandom

from binary_guard_marginal_on_reordered_matching_covers import GuardFiber, integrated_guard_wire
from completing_matching_lanes_from_gate_copies import support_log_coefficients
from deterministic_matching_tilt_scores import exponential
from known_parent_xor_gas import WeightedGas
from passive_packet_perfect_sample import coin
from sampling_the_full_weighted_guard_cover import NativeGuard, bit_index, scatter
from truncating_physical_cycle_scores import depth_for_log_error


class DefectRing:
    """A uniform local nonempty-change proposal with a finite directed-wire envelope."""

    def __init__(self, degree, beta):
        self.degree = degree
        weight = max(1,degree//2)
        w = integrated_guard_wire(beta,weight)
        self.run_ratio = Fraction(w[0][1]*w[1][0],w[0][0]**2)
        self.rate = Fraction(1 << (3*degree+2),1 << (beta*weight)) if degree else Fraction(0)

    def ratio(self, changes):
        runs = (changes & ~(changes << 1)).bit_count()
        return self.run_ratio**runs

    def propose(self, rng):
        """Thin the uniform difference word to the unnormalized positive lane measure."""
        y = rng.randrange(1 << self.degree)
        if not y:
            return None
        keep = (1 << (self.degree+y.bit_count()))*self.ratio(y)/self.rate
        return y if coin(keep,rng) else None


@lru_cache(maxsize=64)
def ring_for(degree,beta):
    return DefectRing(degree,beta)


def ground_factors(rows, tables, free, pinned_word, gate_wire):
    """Compute all multiplicative Boolean interactions on the unpinned coordinates."""
    factors = {}
    multiplicities = Counter(rows)
    representatives = dict(zip(rows,tables,strict=True))
    for row,repeat in multiplicities.items():
        table = representatives[row].weights
        names = tuple(abs(v)-1 for v in row)
        start = bit_index(names,pinned_word)
        positions = tuple(j for j,v in enumerate(names) if v in free)
        for size in range(1,len(positions)+1):
            for part in combinations(positions,size):
                key = tuple(sorted(names[j] for j in part))
                numerator = denominator = 1
                for x in range(1 << size):
                    w = table[start ^ scatter(part,x)]
                    if (size-x.bit_count())%2:
                        denominator *= w
                    else:
                        numerator *= w
                quotient = Fraction(numerator,denominator)
                factors[key] = factors.get(key,Fraction(1))*quotient**repeat
    if any(len(key)>1 and value != 1 for key,value in factors.items()):
        raise ValueError("the actual constant-lane law on free gate bits does not factor")
    return {v:Fraction(gate_wire[1][0],gate_wire[0][0])*factors.get((v,),1) for v in free}


class FreeGateLaw:
    """The common guard is zero. Supplied pins use zero-indexed old variable names."""

    def __init__(self, rows, names, pins=None, beta=256):
        self.native = native = NativeGuard(rows,names,beta)
        self.fiber = fiber = GuardFiber(native,0)
        self.pins = dict(pins or {})
        if any(type(v) is not int or not 0 <= v < names or b not in (0,1)
               for v,b in self.pins.items()):
            raise ValueError("old gate pins must be named binary coordinates")
        self.pinned_word = sum(b << v for v,b in self.pins.items())
        self.free = frozenset(range(names))-self.pins.keys()
        self.rows = tuple(tuple(abs(v)-1 for v in row) for row in native.parent.original)
        self.lanes = tuple(tuple(v-1 for v in group) for group in native.parent.copies[1:names+1])
        self.rings = tuple(ring_for(len(lane)-1,beta) for lane in self.lanes)
        self.orders = tuple(lane[1:] for lane in self.lanes)
        table_at = {t.sites:t for t in fiber.tables if len(t.sites)==3}
        self.tables = [table_at[external[1:]] for _,external,_ in native.local]
        if any(max(tab.weights)>2*min(tab.weights) for tab in self.tables):
            raise ValueError("the native inactive tables exceed the flip envelope")
        self.odds = ground_factors(native.parent.original,self.tables,self.free,self.pinned_word,
                                   integrated_guard_wire(beta))
        self.chance = {v:r/(1+r) for v,r in self.odds.items()}
        incident = [set() for _ in self.lanes]
        for j,row in enumerate(self.rows):
            for i in row:
                incident[i].add(j)
        self.incident = tuple(map(frozenset,incident))
        primal = tuple(frozenset(u for j in links for u in self.rows[j] if u != i)
                       for i,links in enumerate(incident))
        self.neighbors = tuple((adj | frozenset().union(*(primal[u] for u in adj)))-{v}
                               for v,adj in enumerate(primal))
        G = max(2,max(map(len,self.neighbors),default=0))
        overhead = G.bit_length()    # ceil(log2(G+1))
        self.costs = tuple(ring.degree+overhead for ring in self.rings)
        limit = Fraction(1,64*(G+1)**4)
        if any(ring.rate*(1 << cost)>limit for ring,cost in zip(self.rings,self.costs,strict=True)):
            raise ValueError("the distance-two defect envelopes exceed the measured sparse-gas bound")
        self.defect_sites = frozenset(i for i,ring in enumerate(self.rings) if ring.degree)
        rates = [ring.rate or limit/2 for ring in self.rings]
        self.gas = WeightedGas(self.neighbors,rates,self.component_activity,self.thin)

    def constant_lanes(self, gates):
        return sum(1 << v for i,lane in enumerate(self.lanes) if (gates >> i)&1 for v in lane)

    @cached_property
    def reference_mass(self):
        baseline = self.constant_lanes(self.pinned_word)
        fixed = prod(t.weights[bit_index(t.sites,baseline)] for t in self.fiber.tables)
        return fixed*prod(1+x for x in self.odds.values())

    def zone(self, support):
        rows = frozenset().union(*(self.incident[v] for v in support))
        touched = frozenset(v for j in rows for v in self.rows[j] if v in self.free)
        return rows,touched

    def row_ratio(self, j, gates, changes):
        tab = self.tables[j]
        flipped = bit_index(tab.sites,changes)
        if not flipped:
            return Fraction(1)
        baseline = bit_index(self.rows[j],gates)
        return Fraction(tab.weights[baseline ^ flipped],tab.weights[baseline])

    def marks(self, support, rng):
        links,free = self.zone(support)
        gates = self.pinned_word | sum(int(coin(self.chance[v],rng)) << v for v in sorted(free))
        changes = 0
        for v in sorted(support):
            y = self.rings[v].propose(rng)
            if y is None:
                return None
            changes |= scatter(self.orders[v],y)
        for j in sorted(links):
            k = bit_index(self.tables[j].sites,changes).bit_count()
            if k and not coin(self.row_ratio(j,gates,changes)/(1 << k),rng):
                return None
        return free,gates,changes

    def thin(self, support, rng):
        return self.marks(support,rng) is not None

    def outer_word(self, rng):
        occupied = self.gas.sample(self.defect_sites,rng)
        assigned = set()
        gates = self.pinned_word
        changes = 0
        for part in occupied:
            marks = None
            while marks is None:
                marks = self.marks(part,rng)
            free,bits,flips = marks
            if not assigned.isdisjoint(free):
                raise ArithmeticError("two accepted defect components read the same free gate")
            assigned.update(free)
            gates |= bits
            changes |= flips
        gates |= sum(int(coin(self.chance[v],rng)) << v for v in sorted(self.free-assigned))
        return self.constant_lanes(gates) ^ changes

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.native.complete(self.outer_word(rng),rng)

    def induced_series(self, support, degree):
        """Average over just the actually touched public gate bits under the product reference."""
        support = tuple(sorted(support))
        links,choice = self.zone(support)
        free = tuple(sorted(choice))
        sites = tuple(v for i in support for v in self.orders[i])
        result = [Fraction(0)]*(degree+1)
        for g in range(1 << len(free)):
            gates = self.pinned_word | scatter(free,g)
            slice_weight = prod(self.chance[v] if (g >> j)&1 else 1-self.chance[v]
                                for j,v in enumerate(free))
            for x in range(1 << len(sites)):
                changes = scatter(sites,x)
                local = [(i,bit_index(self.orders[i],changes)) for i in support]
                power = sum(self.costs[i] for i,y in local if y)
                if power > degree:
                    continue
                wires = prod(self.rings[i].ratio(y) for i,y in local)
                result[power] += slice_weight*wires*prod(self.row_ratio(j,gates,changes) for j in links)
        return result

    def component_activity(self, component):
        degree = sum(self.costs[v] for v in component)
        return self.induced_series(component,degree)[degree]

    def log_coefficients(self, degree):
        return support_log_coefficients(self.neighbors,self.costs,self.induced_series,degree)

    def partition_bounds(self, tolerance):
        tol = Fraction(tolerance)
        if not 0 < tol <= 1:
            raise ValueError("relative tolerance must be in (0,1]")
        ref = self.reference_mass
        upper = ref*prod(1+r.rate for r in self.rings)
        if upper <= ref*(1+tol):
            return ref,upper
        degree = depth_for_log_error(len(self.lanes),tol/16)
        total_cost = sum(self.costs[v] for v in self.defect_sites)
        if total_cost <= degree:
            total = ref*sum(self.induced_series(self.defect_sites,total_cost))
            return total,total
        mid = sum(self.log_coefficients(degree))
        gap = Fraction(len(self.lanes),1 << degree)
        return max(ref,ref*exponential(mid-gap,tol/8)[0]),min(upper,ref*exponential(mid+gap,tol/8)[1])

    def conditional_atom_bounds(self, word, choices, tolerance):
        weight = self.native.atom_integer(word,choices)
        if word & self.fiber.pinned_mask or any(((word >> self.lanes[i][0]) & 1) != b
                                                for i,b in self.pins.items()):
            return Fraction(0),Fraction(0)
        lo,hi = self.partition_bounds(tolerance)
        return Fraction(weight,hi),Fraction(weight,lo)
