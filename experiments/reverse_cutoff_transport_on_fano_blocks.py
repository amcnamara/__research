"""One ordered-cutoff candidate coupled to the registered stitched physical Fano law."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from random import SystemRandom

from perfect_fano_winding import integer_weights
from passive_packet_perfect_sample import weighted_index
from stitched_fano_source_transfer import StitchedSourceLaw, fano_source
from two_literal_priorities_on_ordinary_covers import priority_pairs


GOOD = (29, 39, 58, 78, 83, 105, 116)
ONE = frozenset(y for y in GOOD if y & 4)
ZERO = frozenset(GOOD) - ONE
SINGLE = frozenset({58})
LEFT_ORDER = (7, 1, 5, 2, 6, 3, 4)
RIGHT_ORDER = (3, 7, 4, 2, 5, 1, 6)


@cache
def sublevel(order):
    scopes, _ = fano_source()
    masks = [sum(1 << (i-1) for i in pair) for pair in priority_pairs(scopes, order)]
    return tuple(x for x in range(128) if sum(x & mask != mask for mask in masks) <= 4)


@cache
def symmetries():
    scopes, _ = fano_source()
    lines = {frozenset(v-1 for v in scope) for scope in scopes}
    maps = []
    for perm in permutations(range(7)):
        if all(frozenset(perm[i] for i in line) in lines for line in lines):
            maps.append(tuple(sum(1 << perm[i] for i in range(7) if x >> i & 1)
                              for x in range(128)))
    return tuple(maps)


class JointPolicy:
    def compile_posterior(self):
        self.mass = {y: sum(cells.values(), F(0)) for y, cells in self.joint.items()}
        self.posterior = {y: (tuple(cells), integer_weights(cells.values()))
                          for y, cells in self.joint.items() if cells}

    def candidate(self, y, rng):
        words, weights = self.posterior[y]
        return words[weighted_index(weights, rng)]


class NearestPolicy(JointPolicy):
    """Joint probabilities of the uniform conjugated cutoff and its nearest decoded word."""

    def __init__(self, order, first, other, two_to_first=0, three_to_first=0):
        maps = [perm for perm in symmetries() if {perm[y] for y in first} == first
                and {perm[y] for y in other} == other]
        states = sublevel(order)
        scale = F(1, len(states)*len(maps))
        self.joint = {y: defaultdict(F) for y in GOOD}
        for x in states:
            d = min((x ^ y).bit_count() for y in GOOD)
            a = sorted(y for y in first if (x ^ y).bit_count() == d)
            b = sorted(y for y in other if (x ^ y).bit_count() == d)
            if not a and not b:
                raise ArithmeticError("a cutoff atom has no allowable nearest decoder")
            split = (0, 0, two_to_first, three_to_first)[d]
            if a and b:
                choices = [(a[0], split), (b[0], 1-split)]
            elif a:
                choices = [(a[0], 1)]
            else:
                choices = [(b[0], 1)]
            for y, chance in choices:
                if chance:
                    for perm in maps:
                        self.joint[perm[y]][perm[x]] += scale*chance
        self.compile_posterior()


class UniformArrival(JointPolicy):
    """Decode the uniform cube to zero on its cheap words, and to a nearest preferred word elsewhere."""

    def __init__(self):
        maps = symmetries()
        self.joint = {y: defaultdict(F) for y in (0, *GOOD)}
        counts = Counter()
        for x in range(128):
            nearest = min(GOOD, key=lambda z: (x ^ z).bit_count())
            y = 0 if x.bit_count() <= (x ^ nearest).bit_count() else nearest
            for perm in maps:
                counts[perm[y], perm[x]] += 1
        for (y, x), n in counts.items():
            self.joint[y][x] = F(n, 128*len(maps))
        self.compile_posterior()


@cache
def policies(next_bit):
    if not next_bit:
        return (NearestPolicy(LEFT_ORDER, ZERO, ONE, three_to_first=F(25, 27)),
                NearestPolicy(RIGHT_ORDER, ZERO, ONE, two_to_first=F(97, 121)))
    return (NearestPolicy(LEFT_ORDER, frozenset(GOOD), frozenset()),
            NearestPolicy(LEFT_ORDER, SINGLE, ONE),
            NearestPolicy(LEFT_ORDER, SINGLE, ONE, two_to_first=1))


@cache
def arrival():
    return UniformArrival()


@cache
def singleton_policy(y):
    perm = next(p for p in symmetries() if p[58] == y and {p[v] for v in ONE} == ONE)
    order = tuple(perm[1 << (v-1)].bit_length() for v in LEFT_ORDER)
    return NearestPolicy(order, frozenset({y}), ONE, three_to_first=F(25, 27))


IMPERFECT = tuple(x for x in range(1, 128) if x not in GOOD)
ZERO_SIDE = tuple(x for x in range(128) if x.bit_count() <= min((x ^ y).bit_count() for y in GOOD))


def interpolate(total, first_mass, lower, upper):
    high = (first_mass-lower*total)/(upper-lower)
    return total-high, high


def disintegrate(weights, next_bit):
    """Split a physical marginal after redirecting each imperfect input to itself."""
    law = arrival()
    redirected = {y: sum(128*mass*weights[x] for x, mass in row.items() if weights[x] and x in IMPERFECT)
                  for y, row in law.joint.items()}
    volume = F(32, 9)*(weights[0]+redirected[0])
    retained = {y: volume*law.mass[y]-redirected[y] for y in GOOD}
    residual = {y: weights[y]-retained[y] for y in GOOD}
    if next_bit:
        base = residual[83]
        single = residual[58]-base
        total = single+sum(residual[y]-base for y in ONE)
        lower, upper = interpolate(total, single, F(5, 32), F(11, 32))
        components = list(zip(policies(1), (7*base, lower, upper)))
    else:
        floor = min(residual[y] for y in ZERO)
        components = [(singleton_policy(y), F(27, 5)*(residual[y]-floor)) for y in sorted(ZERO)]
        total = 3*floor+sum(residual[y] for y in ONE)-F(22, 27)*sum(w for _, w in components)
        lower, upper = interpolate(total, 3*floor, F(5, 27), F(15, 22))
        components.extend(zip(policies(0), (lower, upper)))
    return volume, retained, components


def dyadic_ratio(top, bottom):
    mantissa, shift = top
    divisor, origin = bottom
    return F(mantissa, divisor) * F(2)**(shift-origin)


def small_ratio(top, bottom, precision, upward):
    """Round the quotient at an absolute binary scale without storing enormous denominators."""
    m, e = top
    n, f = bottom
    if not m:
        return F(0)
    if m.bit_length()+e+precision < n.bit_length()+f:
        return F(int(upward), 1 << precision)
    shift = e+precision-f
    if shift >= 0:
        m <<= shift
    else:
        n <<= -shift
    q, r = divmod(m, n)
    return F(q+int(upward and r != 0), 1 << precision)


def choose_enclosed(estimator, precision, rng):
    prefix = width = 0
    while True:
        extra = precision-width
        prefix = (prefix << extra) | rng.getrandbits(extra)
        width = precision
        labels, values, error = estimator(precision)
        lo = [max(0, v-error) for v in values]
        hi = [max(0, v+error) for v in values]
        total_lo, total_hi = sum(lo), sum(hi)
        before = after = 0
        for label, lower, upper in zip(labels, lo, hi):
            after += lower
            if (total_lo and prefix*total_lo >= before*(1 << width)
                    and (prefix+1)*total_hi <= after*(1 << width)):
                return label
            before += upper
        precision *= 2


class ReverseFanoTransport:
    def __init__(self, blocks, decorated=False, repetitions=1024, support="full"):
        _, rows = fano_source()
        self.target = StitchedSourceLaw(rows, blocks, repetitions, decorated)
        if support not in {"full", "perfect", "preferred"}:
            raise ValueError("the raw support must be full, perfect or preferred")
        self.has_zero = support != "preferred"
        self.has_imperfect = support == "full"
        if not self.has_imperfect:
            allowed = {0, *GOOD} if self.has_zero else set(GOOD)
            self.target.words = [[y for y in words if y in allowed] for words in self.target.words]
        self.row_bounds = {}
        self.has_arrival_room = self.check_arrival_room()

    def check_arrival_room(self):
        if not self.has_zero:
            return True
        lo, hi = self.target.bounds(320)
        h = self.target.h
        for b in range(2):
            zero = small_ratio(hi.cell[0, b], lo.cell[58, 0], 320, True)
            if zero >= F(h[0], 1024*h[1]):
                return False
            if self.has_imperfect:
                for x in IMPERFECT:
                    if small_ratio(hi.cell[x, b], lo.cell[0, b], 120, True) >= F(1, 1 << 100):
                        return False
        return True

    def relative_rows(self, precision, next_bit, at_zero):
        key = (precision, next_bit, at_zero)
        if key not in self.row_bounds:
            left, right = self.target.bounds(precision)
            reference = (0, next_bit) if at_zero else (58, 0)
            allowed = list(IMPERFECT) if self.has_imperfect else []
            if not at_zero and self.has_zero:
                allowed.append(0)
            table = {}
            for x in allowed:
                lo = small_ratio(left.cell[x, next_bit], right.cell[reference], precision, False)
                hi = small_ratio(right.cell[x, next_bit], left.cell[reference], precision, True)
                table[x] = lo, hi
            self.row_bounds[key] = table
        return self.row_bounds[key]

    def approximate_weights(self, precision, index, anchor, next_bit, at_zero):
        left, right = self.target.bounds(precision)
        lows = left.suffix[index][anchor]
        highs = right.suffix[index][anchor]
        ratio = dyadic_ratio(lows[1], highs[0])
        ratio_upper = dyadic_ratio(highs[1], lows[0])
        w = [F(0)]*128
        error = 0
        for x, (lo, hi) in self.relative_rows(precision, next_bit, at_zero).items():
            if x & 4:
                lo, hi = lo*ratio, hi*ratio_upper
            w[x] = lo
            error = max(error, hi-lo)
        if at_zero:
            w[0] = F(1)
        else:
            h = self.target.h
            for y in GOOD:
                if y in ONE:
                    factor = 1 if next_bit else F(h[2], h[1])
                    w[y] = ratio*factor
                    error = max(error, (ratio_upper-ratio)*factor)
                elif not next_bit:
                    w[y] = F(1)
                else:
                    w[y] = F(h[2] if y == 58 else h[0], h[3] if y == 58 else h[1])
        return w, error

    def ordinary_candidate(self, i, anchor, b, y, rng):
        def branch(precision):
            w, error = self.approximate_weights(precision, i, anchor, b, False)
            _, retained, components = disintegrate(w, b)
            labels, values = [None], [retained[y]]
            for policy, coefficient in components:
                if policy.mass[y]:
                    labels.append(policy)
                    values.append(coefficient*policy.mass[y])
            return labels, values, 100000*error

        def uniform_row(precision):
            w, error = self.approximate_weights(precision, i, anchor, b, True)
            supply = (1+sum(w[x] for x in ZERO_SIDE if x in IMPERFECT))/36
            row = arrival().joint[y]
            return tuple(row), [128*mass*(supply-(w[x] if x in IMPERFECT else 0))
                                for x, mass in row.items()], 3*error

        first = self.target.first_precision
        policy = choose_enclosed(branch, first, rng) if y else None
        if policy is not None:
            return policy.candidate(y, rng)
        return choose_enclosed(uniform_row, first, rng)

    def coupled_blocks(self, rng):
        """Draw the target first and sample its candidate by exact posterior disintegration."""
        desired = self.target.sample_blocks(rng)
        anchor = (desired[0] >> 2) & 1
        candidate = [0]*self.target.blocks
        for i in reversed(range(self.target.blocks)):
            y = desired[i]
            if i < 4:
                candidate[i] = rng.getrandbits(7)
            elif not self.has_arrival_room:
                trial = rng.getrandbits(7)
                candidate[i] = trial | y if y in GOOD else trial
            elif y in IMPERFECT:
                candidate[i] = y
            else:
                b = (desired[(i+1) % len(desired)] >> 2) & 1
                candidate[i] = self.ordinary_candidate(i, anchor, b, y, rng)
        return candidate, desired

    def sample_blocks(self, edit_limit, rng=None):
        if not isinstance(edit_limit, int) or edit_limit < 0:
            raise ValueError("the total raw edit budget must be a nonnegative integer")
        rng = SystemRandom() if rng is None else rng
        candidate, desired = self.coupled_blocks(rng)
        distance = sum((x ^ y).bit_count() for x, y in zip(candidate, desired))
        return desired if distance <= edit_limit else candidate

    def sample_full(self, edit_limit, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.target.complete_blocks(self.sample_blocks(edit_limit, rng), rng)
