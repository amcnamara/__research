"""Exact two-name law given fresh viability trials on the single queried input.

The given decision must have error at most 1/3 per independent trial.
Only the rare branch consults the true decision by scanning the original groups.
The target temperature is fixed to that of the registered prism.
"""
from fractions import Fraction as F

from exact_pair_after_one_transposed_serial_prism_successor import MergedMarker
from known_parent_xor_gas import scaled_coin
from paying_for_blue_fork_search_in_a_serial_prism import (
    repeated_dyadic, require, zero_run)

NUM = 524643
WIDTH = 27


def vote(decide):
    """Error at most 1/32 even at 1/3 for the base decision."""
    return sum(bool(decide()) for _ in range(29)) >= 15


def shifted_error(d, true, voter, rng):
    """2^d times the probability that strictly more than d out of 2d vote YES
    gives the wrong decision. The true bit is known only on the scan branch.
    """
    transcript = rng.getrandbits(2*d)
    if (transcript.bit_count() > d) == true:
        return False
    left = d
    buf = transcript.to_bytes((2*d+7)//8, "little")
    for j in range(2*d):
        bit = (buf[j//8] >> (j%8)) & 1
        if bit != true and left:
            left -= 1
            if not scaled_coin(F(8), lambda: voter() != true, F(1, 2), rng):
                return False
        elif voter() != bit:
            return False
    require(not left, "a wrong transcript must have d errors")
    return True


class ShiftedFloor:
    """Unmarked chance 1/(T+lambda) where T=1+W, lambda=2^-h if h>0, else 0.

    Fractions in the reserve use lazy fair bits even at large logical widths.
    """
    def __init__(self, rule, h):
        require(h >= 0 and (h or rule.constants), "unfunded empty marked sector")
        self.rule = rule
        self.n = len(rule.p.names)
        self.h = h
        self.margin = self.n + 2 + h
        self.d = self.n + self.margin

    def ticket(self, T, rng):
        """Integer labels 0..T-1 have unit mass, label T has mass lambda."""
        if not self.h:
            return rng.randrange(T)
        while True:
            j = rng.randrange(T+1)
            if j < T or zero_run(rng, self.h):
                return j

    def guessed(self, positive, rng):
        """Even a false positive terminates. It retains its unsupported advance."""
        rule = self.rule
        debt = rule.advance if positive else 0
        T = 1 + rule.constants + debt
        if self.ticket(T, rng):
            return False
        if positive:
            for i, core in rule.groups():
                weight = rule.mass(i, core) - debt
                require(weight >= 0, "unpaid advance on a live group")
                debt = 0
                T += weight
                if weight and self.ticket(T, rng) < weight:
                    return False
        # On a mistaken advance the initial T was charged, no groups found.
        return True

    def tilted(self, T, wrong_unmarked, rng):
        """p + 2^(-margin)*(p-wrong_unmarked), using one spare label."""
        j = self.ticket(T, rng)
        if wrong_unmarked:
            if j != 0:
                return False
            # Refuse a fraction 2^(-margin) * (T-1+lambda) of label zero.
            if not zero_run(rng, self.h):
                return True
            k = rng.getrandbits(self.n + 2)
            return k > T-1 or (k == T-1 and not (
                self.h and zero_run(rng, self.h)))
        if j == 0:
            return True
        # For h > 0 the spare label already has weight 2^-h.
        return j == (T if self.h else 1) and zero_run(rng, self.n+2)

    def ordinary(self, voter, rng):
        positive = sum(voter() for _ in range(2*self.d)) > self.d
        return self.guessed(positive, rng)

    def rare(self, voter, rng):
        T = 1 + self.rule.constants
        for i, core in self.rule.groups():
            T += self.rule.mass(i, core)
        require(T <= (1 << self.n)+1, "more primary words than assignments")
        true = T > 1 + self.rule.constants
        if (not zero_run(rng, self.n)
                and shifted_error(self.d, true, voter, rng)):
            # Wrong guess: all surviving groups are ignored, or none exist.
            false_total = 1 + self.rule.constants + (
                0 if true else self.rule.advance)
            x = self.ticket(false_total, rng) == 0
            return self.tilted(T, x, rng)
        return self.ticket(T, rng) == 0

    def unmarked(self, decide, rng):
        draw = self.rare if zero_run(rng, self.n) else self.ordinary
        return draw(lambda: vote(decide), rng)


class NoisyPair:
    """Pass the recovered ReadOneSix, including its actual edited hot fiber."""
    def __init__(self, rec):
        self.rec = rec
        self.marker = MergedMarker(rec, decision=False)
        self.copies = 2*rec.law.N + 31
        f = rec.fiber.logical_count
        require(f > 0 and not (f & (f-1)) and rec.unit > 0, "invalid logical counts")
        v = (rec.unit & -rec.unit).bit_length()-1
        self.a = rec.unit >> v
        self.zeros = 7*self.copies + v - (f.bit_length()-1)
        require(self.zeros >= 0, "temperature outside the registration")

        h = 0
        self.charged = None
        if not self.marker.rule.constants:
            sel = self.marker.g.lift(self.marker.g.default)
            require(rec.edit.accepts(sel), "inactive solution lost")
            class First:
                @staticmethod
                def choice(seq):
                    return seq[0]

            word = rec.shore.lift((rec.labels[j] for j in sel), First())
            tap, sign = rec.fiber.probe
            require(((word >> tap) & 1) == sign and rec.law.energy(word) ==
                    rec.law.floor, "incorrect default")
            self.charged = word ^ (1 << tap)
            self.defect = rec.law.energy(self.charged)-rec.law.floor
            require(self.defect > 0, "no tapped positive-gap seed")
            h = v + (self.a-1).bit_length() + 8*self.copies*self.defect
        self.floor = ShiftedFloor(self.marker.rule, h)

    def debit(self, rng):
        """Conditional removal probability for the one reserved hot outcome."""
        if rng.getrandbits((self.a-1).bit_length()) >= self.a:
            return False
        return all(rng.randrange(NUM) < (1 << 19)
                   for _ in range(self.copies*self.defect))

    def hot(self, rng):
        rec = self.rec
        if not repeated_dyadic(rng, NUM, 20, self.copies):
            return None
        w = rec.fiber.uniform_logical(rng)
        gap = rec.law.energy(w)-rec.law.floor
        require(gap >= 0, "negative thermal gap")
        if not gap or not repeated_dyadic(rng, NUM, WIDTH, self.copies*(gap-1)):
            return None
        if self.charged == w and self.debit(rng):
            return None
        tap, sign = rec.fiber.probe
        return ((w >> tap) & 1) ^ sign

    def draw(self, decide, rng):
        """The only calls to decide are fresh invocations on the same input."""
        while True:
            if rng.randrange(self.a+1):
                bit = int(not self.floor.unmarked(decide, rng))
                break
            if not zero_run(rng, self.zeros) or not self.floor.unmarked(decide, rng):
                continue
            bit = self.hot(rng)
            if bit is not None:
                break
        a = rng.getrandbits(1)
        return a, a ^ bit
