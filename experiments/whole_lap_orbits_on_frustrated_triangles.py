"""Exact whole-lap orbit transitions and stationary flow on the all-A native law."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from random import SystemRandom

from passive_packet_perfect_sample import weighted_index
from walls_on_three_frustrated_triangle_laps import PATTERNS, positions_by_triangle, private_weight


class LapOrbitLaw:
    def __init__(self, order, penalty_bits=256, *, helper_weights=(1, 1)):
        self.n = len(order)//3
        n = self.n
        if not n or n % 2 or sorted(order) != list(range(3*n)) or any(m % 3 != i//n for i, m in enumerate(order)):
            raise ValueError("use three even laps, one complete named mark per triangle and lap")
        self.order = tuple(order)
        self.bits = penalty_bits
        if type(penalty_bits) is not int or penalty_bits < 1:
            raise ValueError("use a positive integer binary penalty")
        self.t = F(1, 1 << penalty_bits)
        zero, one = map(F, helper_weights)
        if min(zero, one) < 0 or zero+one <= 0:
            raise ValueError("use nonnegative homogeneous helper weights of positive sum")
        scale = lcm(zero.denominator, one.denominator)
        self.helper_weights = int(scale*zero), int(scale*one)
        self.corner = F(zero*self.t+one, zero+one)
        lane_mask = (1 << n)-1
        self.lanes = [lane_mask << (n*j) for j in range(3)]
        self.masks = [sum(m for m, bit in zip(self.lanes, phase) if bit) for phase in PATTERNS]
        self.seams = tuple((j+1)*n-1 for j in range(3))
        positions = positions_by_triangle(order)
        self.touched = tuple(positions[j] for j in sorted({order[k]//3 for k in self.seams}))
        self.checker = sum(1 << i for i in range(1, n, 2))

    def seam_factor(self, h):
        """The actual private mass divided by its three-closed-laps reference."""
        def terms(closed):
            def pair(i):
                following = i+1-self.n if closed and i in self.seams else (i+1) % (3*self.n)
                return (h >> i) & 1, (h >> following) & 1

            base = self.corner ** sum(not any(pair(i)) for i in self.seams)
            for marks in self.touched:
                errors = [a+1-b for a, b in map(pair, marks)]
                base *= self.t**2 + sum(self.t**(a+b) for a, b in combinations(errors, 2))
            return base

        return F(terms(False), terms(True))

    def closed_ratios(self, h):
        # N00-N11 on each circular lap is its length minus twice its one-count.
        return [self.corner ** (2*(h & mask).bit_count()-mask.bit_count()) for mask in self.masks]

    def weights(self, h):
        if h < 0 or h >= 1 << (3*self.n):
            raise ValueError("expected a complete private state word")
        # These differ from the actual four masses by one common positive scalar.
        return [ratio*self.seam_factor(h ^ mask) for ratio, mask in zip(self.closed_ratios(h), self.masks)]

    def draw(self, h, rng=None):
        rng = SystemRandom() if rng is None else rng
        return h ^ self.masks[weighted_index(self.weights(h), rng)]

    def lower_side(self, h):
        return 2*((~h ^ self.checker) & self.lanes[0]).bit_count() < self.n

    def exact_flow(self, *, closed_laps=False):
        """Enumerate every orbit and return its total cut flow divided by the smaller basin mass."""
        score, _ = private_weight(self.order, self.bits, closed_laps=closed_laps,
                                  helper_weights=self.helper_weights)
        total_left = total_right = orbits = 0
        terms = defaultdict(int)
        for h in range(1 << (3*self.n)):
            images = tuple(h ^ mask for mask in self.masks)
            if min(images) != h:
                continue
            orbits += 1
            masses = [score(x) for x in images]
            a = sum(w for x, w in zip(images, masses) if self.lower_side(x))
            b = sum(masses)-a
            total_left += a
            total_right += b
            if a and b:
                common = gcd(a, b)
                terms[(a+b)//common] += (a//common)*b
        flow = sum((F(n, d) for d, n in terms.items()), F(0))
        return flow/min(total_left, total_right), orbits, len(terms)
