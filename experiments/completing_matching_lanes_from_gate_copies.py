"""Sample the physical matching at supplied gate copies and score that specific word."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import ceil, lcm, prod
from random import SystemRandom

from binary_guard_marginal_on_reordered_matching_covers import GuardFiber, pin_table
from deterministic_matching_tilt_scores import exponential
from exact_mixture_of_weakly_coupled_source_phases import log_series
from sampling_mostly_inactive_binary_matching_guards import MostlyInactiveGuard
from sampling_the_full_weighted_guard_cover import Elimination, NativeGuard, Table, bit_index, scatter
from truncating_physical_cycle_scores import depth_for_log_error, subsets


@dataclass(frozen=True)
class FlippedOccurrence:
    site: int
    exterior: tuple
    owners: tuple
    envelope: Fraction
    size: int
    cutoffs: tuple

    def cutoff(self, word):
        return self.cutoffs[bit_index(self.exterior,word)]


def flip_envelope(clause, position, names, bit):
    external = tuple(v for j,v in enumerate(clause.sites) if j != position)
    owners = tuple(v for j,v in enumerate(names) if j != position)
    site = clause.sites[position]
    ratios = []
    for x in range(4):
        baseline = scatter(external,x) | (bit << site)
        low = bit_index(clause.sites,baseline)
        ratios.append(Fraction(clause.weights[low ^ (1 << position)],clause.weights[low]))
    upper = max(Fraction(1),*ratios)
    rates = [r/upper for r in ratios]
    size = lcm(*(r.denominator for r in rates))
    return FlippedOccurrence(site,external,owners,upper,size,tuple(int(r*size) for r in rates))


def weighted_supports(neighbors, costs, degree):
    """List each connected subset with total occurrence degree within the budget."""
    for root,cost in enumerate(costs):
        if not 0 < cost <= degree:
            continue
        start = frozenset({root})
        seen = {start}
        pending = [(start,cost)]
        while pending:
            support,used = pending.pop()
            yield support
            boundary = set().union(*(neighbors[v] for v in support))-support
            for v in boundary:
                if v <= root or used+costs[v] > degree:
                    continue
                extension = support | {v}
                if extension not in seen:
                    seen.add(extension)
                    pending.append((extension,used+costs[v]))


def support_log_coefficients(neighbors, costs, induced_series, degree):
    if type(degree) is not int or degree < 0:
        raise ValueError("nonnegative truncation order required")
    @cache
    def local_log(support):
        return log_series(induced_series(support,degree))
    result = [Fraction(0)]*(degree+1)
    for connected in weighted_supports(neighbors,costs,degree):
        cost = sum(costs[v] for v in connected)
        for smaller in subsets(connected):
            sign = (-1)**(len(connected)-len(smaller))
            coeff = local_log(smaller)
            for j in range(cost,degree+1):
                result[j] += sign*coeff[j]
    return result


class GateCopyLaw(MostlyInactiveGuard):
    """A complete common guard word and one variable-gate bit per old name are supplied."""

    def __init__(self, rows, names, guard_word, gate_word, beta=256):
        if type(gate_word) is not int or not 0 <= gate_word < 1 << names:
            raise ValueError("one old gate-copy bit is required for each name")
        self.native = native = NativeGuard(rows,names,beta)
        self.fiber = fiber = GuardFiber(native,guard_word)
        self.blocks = tuple((v,) for v in range(1,names+1))
        self.lanes = [tuple(v-1 for v in group) for group in native.parent.copies[1:names+1]]
        self.orders = [group[1:] for group in self.lanes]
        self.degrees = tuple(map(len,self.orders))
        self.gate_word = gate_word
        self.gates = {group[0] for group in self.lanes}
        self.constant_lanes = tuple(sum(1 << v for v in group)*((gate_word >> i)&1)
                                    for i,group in enumerate(self.lanes))
        self.reference = fiber.pinned_word | sum(self.constant_lanes)
        self.fixed_mask = fiber.pinned_mask | sum(1 << v for v in self.gates)
        self.reference_mass = self.raw_weight(self.reference)
        self.active_cross = []   # All the actual active clause factors are in the update maps.
        self.flips = [[] for _ in self.lanes]
        tabs = [[] for _ in self.lanes]
        owners = {v:i for i,group in enumerate(self.lanes) for v in group}
        local = {external[1:] for _,external,_ in native.local}
        for tab in fiber.tables:
            if tab.sites in local:
                groups = tuple(owners[v] for v in tab.sites)
                for pos,i in enumerate(groups):
                    bit = (gate_word >> i)&1
                    flip = flip_envelope(tab,pos,groups,bit)
                    self.flips[i].append(flip)
                    weights = (flip.envelope.denominator,flip.envelope.numerator)
                    tabs[i].append(Table((flip.site,),weights[::-1] if bit else weights))
            else:
                pinned = pin_table(tab,self.gates,self.reference)
                if pinned.sites:
                    i, = {owners[v] for v in pinned.sites}
                    tabs[i].append(pinned)
        self.base = [Elimination(tables,order) for tables,order in zip(tabs,self.orders,strict=True)]
        baseline = [prod(t.weights[bit_index(t.sites,self.reference)] for t in tables) for tables in tabs]
        self.excess = tuple(Fraction(p.integer_lower-w,w) for p,w in zip(self.base,baseline,strict=True))
        self.offspring_bound = max((2*d*r for d,r in zip(self.degrees,self.excess,strict=True)),default=0)
        if self.offspring_bound > Fraction(1,2):
            raise ValueError("the actual directed lane envelopes exceed the supported read bound")
        self.neighbors = tuple(frozenset(v for f in row for v in f.owners) for row in self.flips)

    def raw_weight(self, word):
        if (word ^ self.reference) & self.fixed_mask:
            return 0
        return prod(t.weights[bit_index(t.sites,word)] for t in self.fiber.tables)

    def independent_mass(self):
        """Joint envelope mass including the all-constant native physical weight."""
        return self.reference_mass*prod(1+r for r in self.excess)

    def update_map(self, block, rng):
        constant = self.constant_lanes[block]
        gate = self.lanes[block][0]
        candidates = []
        earlier = set()
        while True:
            candidate = self.independent_word(block,rng) | (constant & (1 << gate))
            changed = candidate ^ constant
            marks = []
            for occurrence in self.flips[block]:
                if (changed >> occurrence.site)&1:
                    marks.append((occurrence,rng.randrange(occurrence.size)))
                    earlier.update(occurrence.owners)
            candidates.append((candidate,tuple(marks)))
            if not marks:
                return tuple(candidates),tuple(sorted(earlier))

    def vacancy_estimate(self, tolerance, failure, rng=None):
        """Randomized relative estimate of the unnormalized clamped integer partition."""
        tolerance,failure = Fraction(tolerance),Fraction(failure)
        if not 0 < tolerance <= 1 or not 0 < failure < 1:
            raise ValueError("positive relative tolerance and failure probability required")
        if self.independent_mass() <= self.reference_mass*(1+tolerance):
            return Fraction(self.reference_mass)
        rng = SystemRandom() if rng is None else rng
        n = len(self.blocks)
        error = tolerance/(8*n)
        trials = ceil(1/error**2)*depth_for_log_error(2*n,failure)
        estimate = Fraction(self.reference_mass)
        fixed = {}
        for i,constant in enumerate(self.constant_lanes):
            hits = sum(self._past(rng,(i,),fixed) == (self.fiber.pinned_word | constant)
                       for _ in range(trials))
            estimate /= max(Fraction(1,2),Fraction(hits,trials))
            fixed[i] = constant
        return estimate

    def weighted_supports(self, degree):
        return weighted_supports(self.neighbors,self.degrees,degree)

    def induced_series(self, support, degree):
        """Sum all occurrence configurations in this set against the fixed physical exterior."""
        sites = tuple(v for i in sorted(support) for v in self.orders[i])
        masks = [(sum(1 << v for v in self.orders[i]),self.degrees[i]) for i in support]
        used = set(sites)
        touched = [t for t in self.fiber.tables if not used.isdisjoint(t.sites)]
        reference = prod(t.weights[bit_index(t.sites,self.reference)] for t in touched)
        coeff = [0]*(degree+1)
        for x in range(1 << len(sites)):
            changes = scatter(sites,x)
            power = sum(d for mask,d in masks if mask & changes)
            if power <= degree:
                word = self.reference ^ changes
                coeff[power] += prod(t.weights[bit_index(t.sites,word)] for t in touched)
        return tuple(Fraction(v,reference) for v in coeff)

    def log_coefficients(self, degree):
        return support_log_coefficients(self.neighbors,self.degrees,self.induced_series,degree)

    def partition_bounds(self, tolerance):
        """Deterministic outward relative bounds on this single clamped partition."""
        tol = Fraction(tolerance)
        if not 0 < tol <= 1:
            raise ValueError("relative tolerance must be in (0,1]")
        ref = self.reference_mass
        upper = self.independent_mass()
        if upper <= ref*(1+tol):
            return Fraction(ref),upper
        degree = depth_for_log_error(len(self.lanes),tol/16)
        if sum(self.degrees) <= degree:
            mass = ref*sum(self.induced_series(range(len(self.lanes)),sum(self.degrees)))
            return mass,mass
        if any(r*(1 << (12*d)) > 1 for d,r in zip(self.degrees,self.excess,strict=True)):
            raise ValueError("deterministic log expansion requires the stronger measured degree envelope")
        center = sum(self.log_coefficients(degree))
        radius = Fraction(len(self.lanes),1 << degree)
        lo = exponential(center-radius,tol/8)[0]
        hi = exponential(center+radius,tol/8)[1]
        return max(Fraction(ref),ref*lo),min(upper,ref*hi)

    def conditional_atom_bounds(self, word, choices, tolerance):
        mass = self.native.atom_integer(word,choices)
        if (word ^ self.reference) & self.fixed_mask:
            return Fraction(0),Fraction(0)
        lower,upper = self.partition_bounds(tolerance)
        return mass/upper,mass/lower
