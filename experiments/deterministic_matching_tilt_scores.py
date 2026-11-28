"""Deterministic relative scores for the physical matching tilt and its affine hash bins."""

from fractions import Fraction as F
from functools import cache, lru_cache
from itertools import product
from math import ceil, prod

from affine_physical_xor_path import local_interval, sites
from bounded_activity_chart_choice import rooted_sets
from compressing_native_right_extension_messages import reduce_equations
from exact_mixture_of_weakly_coupled_source_phases import log_series
from tilting_small_orientation_bins import lower_root


def fractional_series(a):
    """Coefficients through the supplied degree of a(t)^(2/3), with a(0)=1."""
    logarithm = log_series(a)
    result = [F(1)]
    for n in range(1, len(a)):
        result.append(F(2, 3*n)*sum(j*logarithm[j]*result[n-j] for j in range(1, n+1)))
    return result


def exponential(x, precision):
    steps = max(1, ceil(abs(x)))
    argument = abs(x)/steps
    lower = term = F(1)
    j = 0
    while True:
        j += 1
        term *= argument/j
        if 2*term <= precision/(4*steps):
            upper = lower+2*term
            break
        lower += term
    lo, hi = lower**steps, upper**steps
    return (lo, hi) if x >= 0 else (1/hi, 1/lo)


def subsets(values):
    seq = tuple(sorted(values))
    for mask in range(1 << len(seq)):
        yield frozenset(seq[j] for j in sites(mask))


def components(marked, ports):
    remaining = set(marked)
    while remaining:
        root = remaining.pop()
        visited, pending = {root}, [root]
        while pending:
            adjacent = remaining.intersection(ports[pending.pop()])
            remaining.difference_update(adjacent)
            pending.extend(adjacent)
            visited.update(adjacent)
        yield frozenset(visited)


class TiltedSeries:
    def __init__(self, ports, reads, rates, activity):
        self.ports, self.reads, self.rates = tuple(ports), tuple(reads), tuple(rates)
        self.activity = activity
        if len(ports) != len(rates) or len(reads) != len(rates) or min(rates) <= 0:
            raise ValueError("expected a positive rate and orientation scope at every site")
        zones = {}
        for v, scope in enumerate(reads):
            if len(scope) > 2 or sum(rates[w] for w in ports[v] | {v}) >= F(1, 64):
                raise ValueError("the single-edge influence certificate failed")
            for i in scope:
                zones.setdefault(i, set()).add(v)
        if any(sum(rates[v] for v in zone) >= F(1, 320) for zone in zones.values()):
            raise ValueError("an orientation reaches too much marked weight")
        self.joined = tuple(frozenset(ports[v]).union(*(zones[i] for i in scope))-{v}
                            for v, scope in enumerate(reads))
        self.graph = frozenset(range(len(rates)))

    def coefficients(self, degree, pins=None):
        pins = {} if pins is None else dict(pins)
        fixed = sum(bit << i for i, bit in pins.items())
        @cache
        def term(component, projection):
            return self.activity(component, projection)

        @cache
        def local_log(vertices):
            if not vertices:
                return (F(0),)*(degree+1)
            free = sorted({i for v in vertices for i in self.reads[v]} - pins.keys())
            terms = []
            for occupied in subsets(vertices):
                if len(occupied) > degree:
                    continue
                parts = []
                for c in components(occupied, self.ports):
                    mask = sum(1 << i for i in {i for v in c for i in self.reads[v]})
                    parts.append((c, mask))
                terms.append((len(occupied), parts))
            average = [F(0)]*(degree+1)
            for bits in product((0, 1), repeat=len(free)):
                word = fixed | sum(bit << i for bit, i in zip(bits, free))
                polynomial = [F(0)]*(degree+1)
                for size, parts in terms:
                    polynomial[size] += prod(term(c, word & mask) for c, mask in parts)
                for j, coefficient in enumerate(fractional_series(polynomial)):
                    average[j] += coefficient
            return tuple(log_series([x/(1 << len(free)) for x in average]))

        answer = [F(0)]*(degree+1)
        remaining = self.graph
        for root in sorted(self.graph):
            for support, _ in rooted_sets(self.joined, remaining, root, degree):
                for u in subsets(support):
                    sign = -1 if (len(support)-len(u)) % 2 else 1
                    values = local_log(u)
                    for j in range(len(support), degree+1):
                        answer[j] += sign*values[j]
            remaining = remaining-{root}
        return answer

    def interval(self, tolerance, pins=None, log_error=F(0)):
        tolerance = F(tolerance)
        if not 0 < tolerance <= 1 or not 0 <= log_error <= tolerance/32:
            raise ValueError("an interpolation interval needs a valid error budget")
        radius = 3*sum(self.rates)*F(3, 4)
        degree = 0
        while radius > tolerance/32:
            radius *= F(3, 4)
            degree += 1
        middle = sum(self.coefficients(degree, pins), F(0)) if degree else F(0)
        return (exponential(middle-radius-log_error, tolerance/4)[0],
                exponential(middle+radius+log_error, tolerance/4)[1])


class MatchingTiltScores:
    """Masses are expressed in units of the active empty mass for one complete orientation."""
    def __init__(self, physical):
        self.physical = physical
        self.width = len(physical.pairs)
        self.stage = physical.individual(0, 0)
        st = self.stage
        self.empty_mass = st.scale*st.reference(1)
        self.phase_error = 2*F(3, 5)**st.base.n
        self.original_bounds = (st.base.n >= 242*self.width and st.base.penalty <= F(1, 2**96)
                                and st.theta*len(st.base.letters) <= F(st.base.n, 102400))
        self._series = None
        self._fixed_stage = lru_cache(maxsize=4*self.width)(lambda u: physical.individual(u, u))

    def series(self):
        if self._series is None:
            st = self.stage
            by_edge = {st.scopes[i]: i for i in range(len(st.edge_groups))}
            orientation = {by_edge[edge]: j for j, pair in enumerate(self.physical.pairs) for edge in pair}
            selector_rate = min(st.base.penalty, F(1, 2**96)) if st.base.n == 1 else st.base.penalty
            rates = [selector_rate]*st.base.n+[st.theta]*len(st.base.letters)
            reads = [frozenset(orientation[i] for i in blocks if i in orientation) for blocks in st.at]
            self._series = TiltedSeries([st.port(v) for v in range(len(rates))], reads, rates,
                                       lambda c, word: self._fixed_stage(word).activity(1, c))
        return self._series

    def fine_sum(self, pins, tolerance, accept=None):
        free, lift = self.physical.tilt.fiber(pins)
        lower = F(0)
        for u in range(1 << len(free)):
            word = lift(u)
            if accept is None or accept(word):
                ratio = F(self.physical.exact_mass(word), self.empty_mass)
                lower += lower_root(ratio**2, 3, tolerance)
        return lower, (1+tolerance)*lower

    def scaled_sum(self, pins, tolerance):
        tolerance = F(tolerance)
        if not 0 < tolerance <= 1:
            raise ValueError("relative error must lie in (0,1]")
        free, lift = self.physical.tilt.fiber(pins)
        if not free:
            lo, hi = local_interval(self._fixed_stage(lift(0)), tolerance/8)
            err = tolerance/8
            return (lower_root(F(lo, self.empty_mass)**2, 3, err),
                    (1+err)*lower_root(F(hi, self.empty_mass)**2, 3, err))
        if not self.original_bounds or self.phase_error > tolerance/32:
            return self.fine_sum(pins, tolerance)
        lo, hi = self.series().interval(tolerance, pins, self.phase_error)
        return (1 << len(free))*lo, (1 << len(free))*hi

    def pin_probability(self, pins, epsilon):
        if not 0 < epsilon <= 1:
            raise ValueError("relative error must lie in (0,1]")
        e = F(epsilon)/8
        lo, hi = self.scaled_sum(pins, e)
        base_lo, base_hi = self.scaled_sum({}, e)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))

    def optimal_cost(self, epsilon):
        if not 0 < epsilon <= 1:
            raise ValueError("relative error must lie in (0,1]")
        e = F(epsilon)/16
        lo, hi = self.scaled_sum({}, e)
        base_lo, base_hi = local_interval(self.physical.matched, e)
        return lo**3*F(self.empty_mass, base_hi)**2, hi**3*F(self.empty_mass, base_lo)**2

    def affine_bin(self, rows, epsilon):
        epsilon = F(epsilon)
        rows = tuple(rows)
        if not 0 < epsilon <= 1 or any(m < 0 or m >> self.width or rhs not in (0, 1) for m, rhs in rows):
            raise ValueError("invalid affine hash rows or accuracy")
        basis = reduce_equations(rows)
        if basis is None:
            return F(0), F(0)
        if not basis:
            return F(1), F(1)
        rank = len(basis)
        accuracy = epsilon/(32*3**rank)
        if not self.original_bounds or 4*self.phase_error > accuracy/2:
            def accepts(word):
                return all((word & mask).bit_count() % 2 == rhs for mask, rhs in basis)
            lo, hi = self.fine_sum({}, epsilon/8, accepts)
            base_lo, base_hi = self.fine_sum({}, epsilon/8)
            return F(lo, base_hi), min(F(1), F(hi, base_lo))

        dual = [(0, 0)]
        for mask, rhs in basis:
            dual += [(a ^ mask, b ^ rhs) for a, b in dual]
        base_lo, base_hi = self.scaled_sum({}, accuracy/16)
        low = high = F(1)
        for mask, sign in dual[1:]:
            if F(9, 10)**mask.bit_count()+4*self.phase_error <= accuracy:
                low -= accuracy
                high += accuracy
                continue
            positions = sites(mask)
            for values in product((0, 1), repeat=len(positions)):
                lo, hi = self.scaled_sum(dict(zip(positions, values)), accuracy/16)
                a, b = F(lo, base_hi), F(hi, base_lo)
                if (sum(values)+sign) % 2:
                    low -= b
                    high -= a
                else:
                    low += a
                    high += b
        return max(F(0), low/(1 << rank)), min(F(1), high/(1 << rank))

    def cut_atom(self, masks, left, right, parents, completion, epsilon, optimal_bins=False):
        """Score a full physical atom of the affine-bin proposal with exact conditional completion."""
        masks = tuple(masks)
        if not 0 < epsilon <= 1 or any(mask < 0 or mask >> self.width for mask in masks):
            raise ValueError("invalid binary hash or accuracy")
        st = self.physical.individual(left, right)
        rows = reduce_equations((mask, 0) for mask in masks)
        if any(((left ^ right) & mask).bit_count() % 2 for mask, _ in rows):
            return F(0), F(0)
        weight = st.atom_weight(parents, completion)
        if not weight:
            return F(0), F(0)
        e = F(epsilon)/128
        lower, upper = local_interval(st, e)
        low, high = F(weight, upper), F(weight, lower)
        for word in (left, right):
            pins = {i: (word >> i) & 1 for i in range(self.width)}
            a, b = self.pin_probability(pins, e)
            low *= a
            high *= b
        if not rows:
            return low, high
        observed = tuple((mask, (left & mask).bit_count() % 2) for mask, _ in rows)
        a, b = self.affine_bin(observed, e)
        if not optimal_bins:
            return low/b, high/a
        total_low = total_high = F(0)
        for rhs in product((0, 1), repeat=len(rows)):
            equations = tuple((row[0], bit) for row, bit in zip(rows, rhs))
            bl, bh = (a, b) if equations == observed else self.affine_bin(equations, e)
            total_low += lower_root(bl**3, 2, e)
            total_high += (1+e)*lower_root(bh**3, 2, e)
        return (low/((1+e)*lower_root(b, 2, e)*total_high),
                high/(lower_root(a, 2, e)*total_low))
