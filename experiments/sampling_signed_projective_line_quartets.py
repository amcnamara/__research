"""Decode noisy projective-line quartets and sample their original finite-temperature printers."""

from collections import Counter
from fractions import Fraction as Q
from functools import cached_property
from random import SystemRandom

from passive_packet_perfect_sample import coin
from perfect_fano_winding import exact_choice
from projective_line_native_profiles import recognize_quartets
from winding_at_signed_five_row_junctions import COLD, complete_source_word, floor_log2, thermal_table


def consistent_section(geometry, signs):
    """Use zero basis values and verify every received parity, including redundant lines."""
    word = 0
    for a in range(1, geometry.order):
        generator = a & -a
        other = a ^ generator
        if other:
            bit = (word >> (other-1) ^ signs >> geometry.line_index(generator, other)) & 1
            word |= bit << (a-1)
    return word if geometry.syndrome(word) == signs else None


def majority_line_section(geometry, signs):
    """Vote on every line and return a verified binary section when the votes agree."""
    if type(signs) is not int or not 0 <= signs < 1 << len(geometry.lines):
        raise ValueError("a Boolean sign is required on each projective line")
    direct = consistent_section(geometry, signs)
    if direct is not None:
        return direct, 0
    corrected = 0
    n = geometry.order
    for j, (a, b, c) in enumerate(geometry.lines):
        ones = 0
        for v in range(1, n):
            if v in (a, b, c):
                continue
            i = geometry.line_index(a, v)
            k = geometry.line_index(b, a ^ v)
            h = geometry.line_index(c, v)
            ones += (signs >> i ^ signs >> k ^ signs >> h) & 1
        bit = (signs >> j & 1) if 2*ones == n-4 else int(2*ones > n-4)
        corrected |= bit << j
    word = consistent_section(geometry, corrected)
    errors = corrected ^ signs
    return word, errors


def recover_line_signs(geometry, signs):
    """Return a section of the closest consistent codeword throughout the unique radius."""
    word,errors = majority_line_section(geometry,signs)
    if word is None or errors.bit_count() > geometry.order//4-1:
        raise ValueError("no projective-line signing within the unique decoding radius")
    return word, errors


class ProjectiveQuartetLaw:
    def __init__(self, rows, decorated=False, t=COLD, *, free_names=()):
        self.rows = tuple(tuple(row) for row in rows)
        self.geometry, self.names, self.signs = recognize_quartets(self.rows)
        self.free_names = tuple(free_names)
        anchor = max(self.names) + 1
        last = anchor + (13 if decorated else 10)*len(self.rows)
        active = set(self.names)
        if (len(set(self.free_names)) != len(self.free_names)
                or any(type(v) is not int or v <= 0 or v in active or anchor <= v <= last
                       for v in self.free_names)):
            raise ValueError("free names must be distinct from active and native private sites")
        self.decorated, self.t = decorated, Q(t)
        if not 0 < self.t <= 1:
            raise ValueError("expected a positive rational activity at most one")
        h0, h1, h2, h3 = thermal_table(decorated, self.t)
        self.good, self.bad = h1**3*h3, h0*h2**3
        self.ratio = self.bad / self.good
        if self.t == 1:
            self.minimum = None
            return
        self.base, self.errors = recover_line_signs(self.geometry, self.signs)
        self.minimum = self.errors.bit_count()
        n = self.geometry.order
        d = n//2 - 1
        self.single = [d - 2*(self.errors & star).bit_count() for star in self.geometry.stars[1:]]
        self.slope = n//12
        if n >= 32:
            power = self.ratio**self.slope
            exponent = min(n-1, floor_log2(1/power))
            self.den = 1 << exponent
            self.step = self.den * power
            self.exception = next((i for i, e in enumerate(self.single) if e < self.slope), None)
            assert sum(e < self.slope for e in self.single) <= 1
            self.vacant_seeds = self.den**(n-1)
            self.product_seeds = (self.den+1)**(n-1)

    def source_bits(self, word):
        return {name: word >> i & 1 for i, name in enumerate(self.names[1:])}

    def source_loss(self, word):
        return (self.geometry.syndrome(word) ^ self.signs).bit_count()

    def _orbit_representatives(self):
        """Gray traversal of functions vanishing on the chosen additive basis."""
        free = [a for a in range(1, self.geometry.order) if a & (a-1)]
        word = syndrome = 0
        for step in range(1 << len(free)):
            if step:
                a = free[(step & -step).bit_length()-1]
                word ^= 1 << (a-1)
                syndrome ^= self.geometry.stars[a]
            yield word, (syndrome ^ self.signs).bit_count()

    @cached_property
    def _small_menu(self):
        by_loss = {}
        for word, loss in self._orbit_representatives():
            by_loss.setdefault(loss, []).append(word)
        levels = sorted(by_loss)
        weights = [len(by_loss[e]) * self.ratio**(e-self.minimum) for e in levels]
        return by_loss, levels, weights

    def sample_junction(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        g = self.geometry
        if self.t == 1:
            return rng.getrandbits(g.points)
        if g.order <= 16:
            by_loss, levels, weights = self._small_menu
            level = exact_choice(levels, weights, rng)
            return rng.choice(by_loss[level]) ^ rng.choice(g.linear)
        while True:
            word = self._try_junction(rng)
            if word is not None:
                return word

    def _try_junction(self, rng):
        g = self.geometry
        center = rng.randrange(g.order)
        start = self.base ^ g.linear[center]
        if self.exception is not None and rng.randrange(self.product_seeds+self.vacant_seeds) < self.vacant_seeds:
            i = self.exception
            if all(coin(self.ratio, rng) for _ in range(self.single[i])):
                return start ^ (1 << i)
            return None
        error = sum((rng.randrange(self.den+1) == 0) << i for i in range(g.points))
        size = error.bit_count()
        if not size:
            return start
        if self.exception is not None and error == 1 << self.exception:
            return None
        word = start ^ error
        if g.nearest(word ^ self.base) != center:
            return None
        remaining = self.source_loss(word) - self.minimum - self.slope*size
        assert remaining >= 0
        if (all(coin(self.step, rng) for _ in range(size))
                and all(coin(self.ratio, rng) for _ in range(remaining))):
            return word
        return None

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        sources = self.source_bits(self.sample_junction(rng))
        word = complete_source_word(self.rows, self.decorated, self.t, sources, rng)
        word.update((v, rng.randrange(2)) for v in self.free_names)
        return word

    def relative_source_sum(self, epsilon):
        """Sum the junction weights relative to the minimum-energy weight of one word."""
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must belong to (0,1]")
        g = self.geometry
        if self.t == 1:
            return Q(1 << g.points)
        if g.order >= 32:
            # The nearest-center regions of size zero or one are disjoint.
            single_counts = Counter(self.single)
            lower = 1 + sum(count*self.ratio**e for e, count in single_counts.items())
            tail = Q(self.product_seeds, self.vacant_seeds) - 1 - Q(g.points, self.den)
            if tail <= epsilon*lower:
                return g.order*lower
        levels = Counter(e for _, e in self._orbit_representatives())
        return g.order*sum(count*self.ratio**(e-self.minimum) for e, count in levels.items())

    def relative_partition(self, epsilon):
        n_lines = len(self.geometry.lines)
        minimum = self.minimum or 0
        base_weight = self.good**(n_lines-minimum) * self.bad**minimum
        return (1 << (len(self.rows)+1+len(self.free_names))) * base_weight * self.relative_source_sum(epsilon)

    def minimizing_junction(self):
        if self.t == 1:
            return recover_line_signs(self.geometry, self.signs)[0]
        return self.base

    def minimum_word(self):
        """Return an attaining full named word whenever the sign decoder succeeds."""
        sources = self.source_bits(self.minimizing_junction())
        word = complete_minimum_source_word(self.rows, self.decorated, sources)
        word.update((v, 0) for v in self.free_names)
        return word


def complete_minimum_source_word(rows, decorated, sources):
    """Attain the ordinary source loss in the actual native order with anchor zero."""
    word = dict(sources)
    cursor = max(word) + 1
    word[cursor] = 0
    for row in rows:
        first = next((j for j, lit in enumerate(row) if word[abs(lit)] == (lit > 0)), None)
        current = 0
        for j in range(3):
            following = current ^ (j == first)
            word[cursor+1], word[cursor+2], word[cursor+3] = following, 1, 1
            cursor += 3
            if decorated:
                cursor += 1
                word[cursor] = 1-current
            current = following
        cursor += 1
        word[cursor] = 0
    return word
