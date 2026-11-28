"""Joint even triangle records and private defects on the stratified all-A laps."""

from collections import Counter
from fractions import Fraction as F
from functools import cached_property, lru_cache
from itertools import product
from random import SystemRandom
from types import SimpleNamespace

from budgeted_cuts_on_euler_clause_orders import triangle_law
from known_parent_xor_gas import WeightedGas, chart_selector
from passive_packet_perfect_sample import coin, weighted_index
from signed_helper_lap_orbits import print_law
from walls_on_three_frustrated_triangle_laps import PATTERNS, positions_by_triangle


class FourPhaseLaps:
    def __init__(self, order, penalty_bits=256, *, helper_corners=None):
        self.order = tuple(order)
        self.length = len(self.order)
        self.n = n = self.length // 3
        if (n < 4 or n % 4 or sorted(self.order) != list(range(3*n))
                or any(mark % 3 != i//n for i, mark in enumerate(self.order))):
            raise ValueError("supply three even laps with each named edge in its own lane")
        self.positions = positions_by_triangle(self.order)
        classes = Counter(tuple(i % 2 for i in row) for row in self.positions)
        if classes != Counter({pattern: n//4 for pattern in PATTERNS}):
            raise ValueError("the four even parity-slot classes must have equal sizes")
        if not isinstance(penalty_bits, int) or penalty_bits < 2 or penalty_bits % 2:
            raise ValueError("use a positive even bit penalty for rational half-wall weights")
        self.penalty = penalty_bits
        self.t = F(1, 1 << penalty_bits)
        self.half_wall = F(1, 1 << (penalty_bits//2))
        self.mask = (1 << self.length)-1
        self.alternating = sum(1 << i for i in range(1, self.length, 2))
        self.starts = sum(1 << (j*n) for j in range(3))
        self.helper_corners = ((0, 0),)*self.length if helper_corners is None else tuple(map(tuple, helper_corners))
        if len(self.helper_corners) != self.length or any(pair not in ((0,0), (0,1), (1,0), (1,1))
                                                          for pair in self.helper_corners):
            raise ValueError("supply one forbidden private pair per outgoing printed helper clause")
        left = sum(a << i for i, (a, b) in enumerate(self.helper_corners))
        right = sum(b << i for i, (a, b) in enumerate(self.helper_corners))
        self.incoming_corners = tuple((self.previous(left, closed), self.previous(right, closed))
                                      for closed in (False, True))
        self.full_labels = tuple(tuple(self._slot_bits(v, a) for a in range(32)) for v in range(n))
        rows = [set() for _ in range(n)]
        for i, mark in enumerate(self.order):
            if i % n == 0:
                continue
            u, v = mark//3, self.order[i-1]//3
            rows[u].add(v)
            rows[v].add(u)
        self.ports = tuple(map(frozenset, rows))

    def _slot_bits(self, vertex, label):
        record, flags = divmod(label, 8)
        row = self.positions[vertex]
        z = sum(bit << i for bit, i in zip(PATTERNS[record], row))
        errors = sum(((flags >> j) & 1) << i for j, i in enumerate(row))
        return z, errors

    def packed(self, labels):
        z = flags = 0
        for v, label in enumerate(labels):
            bits, errors = self.full_labels[v][label]
            z |= bits
            flags |= errors
        b = z ^ self.alternating
        return b, (self.mask ^ b) ^ flags

    def previous(self, word, closed):
        if closed:
            return ((word << 1) & self.mask & ~self.starts) | ((word >> (self.n-1)) & self.starts)
        return ((word << 1) & self.mask) | (word >> (self.length-1))

    def exponents(self, b, h, mode):
        if mode not in ("open", "closed", "printed"):
            raise ValueError("expected an open, closed or printed successor")
        previous_b = self.previous(b, mode == "closed")
        previous_h = self.previous(h, mode == "closed")
        present = self.mask if mode != "open" else self.mask ^ self.starts
        helpers = present if mode != "open" else present ^ (self.starts << 1)
        alternate = (b ^ previous_b) & present
        walls = (present ^ alternate).bit_count()
        paid = (alternate & (h ^ ~b)).bit_count()
        left, right = self.incoming_corners[mode == "closed"]
        hits = (helpers & ~((h ^ right) | (previous_h ^ left))).bit_count()
        return walls + 2*paid, hits

    @lru_cache(maxsize=2048)
    def relative_weight(self, half_units, zero_edges):
        return self.half_wall**half_units * ((1+self.t)/2)**zero_edges

    def weight(self, b, h, mode):
        return self.relative_weight(*self.exponents(b, h, mode))

    @cached_property
    def unit(self):
        """Common absolute scale before applying helper-corner factors to an alternating phase."""
        return (1 << (2*self.length+1)) * self.t**(3*self.length//2)

    @cached_property
    def empty_weights(self):
        return tuple(self.weight(*self.packed([8*p]*self.n), "open") for p in range(4))

    @cached_property
    def residual_envelope(self):
        return max(self.empty_weights)/32**self.n

    def phase(self, labels):
        counts = Counter(a//8 for v, a in enumerate(labels) if not self.full_labels[v][a][1] & ~self.starts)
        return next((p for p, count in counts.items() if 2*count > self.n), None)

    @property
    def integer_scale(self):
        return 1 << ((2*self.penalty+1)*self.length)

    @lru_cache(maxsize=2048)
    def integer_weight(self, half_units, zero_edges):
        bits = (2*self.penalty+1)*self.length - (self.penalty//2)*half_units - (self.penalty+1)*zero_edges
        return ((1 << self.penalty)+1)**zero_edges << bits

    def enumerate_words(self, canonical=False):
        """Stream pairs and their chart ownership, optionally fixing the three free start errors to zero."""
        for records in product(range(4), repeat=self.n):
            z = sum(self.full_labels[v][8*p][0] for v, p in enumerate(records))
            b = z ^ self.alternating
            phase = next((p for p in range(4) if 2*records.count(p) > self.n), None)
            candidates = [sum(1 << i for i in self.positions[v]) for v, p in enumerate(records) if p == phase]
            for h in range(1 << self.length):
                flags = h ^ (self.mask ^ b)
                if canonical and flags & self.starts:
                    continue
                flags &= ~self.starts
                has_majority = candidates and 2*sum(not (m & flags) for m in candidates) > self.n
                yield b, h, phase if has_majority else None

    @cached_property
    def literal(self):
        if any(a or b for a, b in self.helper_corners):
            return print_law(self.order, self.helper_corners)
        return triangle_law(self.order, [(0, 1)]*self.length, frustrated=range(self.n))

    def complete(self, b, h, rng):
        """Draw the original Boolean sites conditional on this geometry and private word."""
        word = {v: rng.randrange(2) for v in self.literal.core.variables}
        for v, (first, second, _) in enumerate(self.positions):
            word[2*v+2] = word[2*v+1] ^ ((b >> first) & 1)
            word[2*v+3] = word[2*v+2] ^ ((b >> second) & 1)
        for i, transfer in enumerate(self.literal.transfers):
            packet = transfer.packet
            left = (h >> i) & 1
            right = (h >> ((i+1) % self.length)) & 1
            word[packet.left] = left
            if (left, right) == self.helper_corners[i]:
                word[packet.helpers[0]] = weighted_index((self.t, 1), rng)
            else:
                word[packet.helpers[0]] = rng.randrange(2)
        return word

    def residual_at(self, rank):
        """Return the residual word owning this integer rank, or reject an unused rank."""
        for b, h, phase in self.enumerate_words(canonical=True):
            if phase is None:
                mass = self.integer_weight(*self.exponents(b, h, "open"))
                if rank < mass:
                    return b, h
                rank -= mass
        return None

    def prepare_sampler(self):
        """Exact on the two internal-wall promises proved for typical stratified orders."""
        if self.penalty < 256:
            raise ValueError("the four-phase envelope requires at least the native cold penalty")
        charts = [PhaseGas(self, p) for p in range(4)]
        envelope = self.residual_envelope
        rank_count = self.integer_scale * envelope
        assert rank_count.denominator == 1
        choose = chart_selector([*charts, SimpleNamespace(host=frozenset())], [*self.empty_weights, envelope])

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                branch = choose(rng)
                if branch == 4:
                    pair = self.residual_at(rng.randrange(rank_count.numerator))
                else:
                    pair = charts[branch].majority_pair(rng)
                if pair is None:
                    continue
                b, h = pair
                for j in range(3):
                    h ^= rng.randrange(2) << (j*self.n)
                if coin(self.weight(b, h, "printed") / self.weight(b, h, "open"), rng):
                    return self.complete(b, h, rng)
        return draw


LABEL_RATE = F(1, 1 << 14)
SUPPORT_RATE = 31*LABEL_RATE
# At least one whole energy unit on every nonempty canonical component. At
# larger sizes its s/18 lower bound gives the geometric tail on a degree-six host.
VACANCY_WIDTH = (sum(36**(s-1)*31**s for s in range(1, 19))*F(1, 1 << 256)
                 + SUPPORT_RATE*(36*SUPPORT_RATE)**18/(1-36*SUPPORT_RATE))
SIGNED_LABEL_RATE = F(1, 1 << 12)
SIGNED_RATE = 31*SIGNED_LABEL_RATE
# Relative to the empty phase, changing s named labels can increase at most
# six helper factors per name. For larger sets use the 12-bit activity bound.
SIGNED_VACANCY_WIDTH = (sum(36**(s-1)*31**s*(1 << (6*s)) for s in range(1, 15))*F(1, 1 << 256)
                        + SIGNED_RATE*(36*SIGNED_RATE)**14/(1-36*SIGNED_RATE))


class PhaseGas(WeightedGas):
    def __init__(self, law, phase):
        self.law, self.phase_index = law, phase
        self.baseline = 8*phase
        self.empty = law.empty_weights[phase]
        unit_backgrounds = all(weight == 1 for weight in law.empty_weights)
        self.label_rate = LABEL_RATE if unit_backgrounds else SIGNED_LABEL_RATE
        self.vacancy_width = VACANCY_WIDTH if unit_backgrounds else SIGNED_VACANCY_WIDTH
        self.options = tuple(tuple(a for a in range(32) if a != self.baseline
                                   and not (law.full_labels[v][a][1] & law.starts)) for v in range(law.n))
        super().__init__(law.ports, [31*self.label_rate]*law.n, self.component_mass, self.thin_labels)

    def decoration_weight(self, sites, labels):
        word = [self.baseline]*self.law.n
        for v, a in zip(sites, labels, strict=True):
            word[v] = a
        return self.law.weight(*self.law.packed(word), "open") / self.empty

    @lru_cache(maxsize=512)
    def component_mass(self, component):
        if 2*len(component) > self.law.n:
            return F(0)
        sites = sorted(component)
        return sum(self.decoration_weight(sites, labels) for labels in product(*(self.options[v] for v in sites)))

    def draw_decoration(self, component, rng):
        if 2*len(component) > self.law.n:
            return None
        sites = sorted(component)
        # Give each of the 31 nonbaseline labels a uniform proposal slot. A
        # forbidden start flag makes its slot empty and keeps the thinning exact.
        labels = []
        for v in sites:
            slot = rng.randrange(31)
            if slot >= len(self.options[v]):
                return None
            labels.append(self.options[v][slot])
        weight = self.decoration_weight(sites, labels)
        return dict(zip(sites, labels)) if coin(weight/self.label_rate**len(sites), rng) else None

    def thin_labels(self, component, rng):
        return self.draw_decoration(component, rng) is not None

    def bounds(self, graph, v, relative_width):
        if self.vacancy_width <= relative_width:
            return F(1), 1+self.vacancy_width
        return super().bounds(graph, v, relative_width)

    def majority_pair(self, rng):
        components = self.sample(self.host, rng)
        if 2*sum(map(len, components)) >= self.law.n:
            return None
        labels = [self.baseline]*self.law.n
        for component in components:
            decoration = self.draw_decoration(component, rng)
            while decoration is None:
                decoration = self.draw_decoration(component, rng)
            for v, label in decoration.items():
                labels[v] = label
        return self.law.packed(labels)
