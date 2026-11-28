"""Native cold weights, exact draws and counts on expanding mixed OR/XOR sheets."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q

from affine_product_side_search import solve_rows
from bounded_activity_chart_choice import choose_chart, partition_bounds
from fusing_crossing_xors_in_warm_loss_records import recognize_stars
from passive_packet_perfect_sample import perfect_gas, weighted_index
from sampling_cold_native_xor_phases import set_mask

COLD = Q(1, 1 << 256)
ENVELOPE = Q(1, 1 << 128)


@dataclass(frozen=True)
class LeafPair:
    host: int
    ends: tuple
    xor: bool
    # XOR uses its prescribed parity. OR uses its forbidden host bit and end corner.
    sign: int
    corner: int = 0

    def cost(self, host_bit, pair_word):
        if self.xor:
            return host_bit ^ (pair_word.bit_count() % 2) ^ self.sign
        return int(host_bit == self.sign and pair_word == self.corner)


class MixedSheet:
    """Read literal names. Core bit positions follow sorted core names only."""

    def __init__(self, clauses, *, leaf_pins=None):
        self.stars, exterior = recognize_stars(clauses)
        protected = {v for star in self.stars for v in star.sites}
        degree = Counter(v for scope, _ in exterior for v in scope)
        leaves, retained, arms = [], [], []
        centers = [(star.center, star.sign) for star in self.stars]
        for scope, charge in exterior:
            fresh = tuple(v for v in scope if v not in protected and degree[v] == 1)
            if len(fresh) < 2:
                retained.append((scope, charge))
                continue
            if len(fresh) != 2:
                raise ValueError("expected a private row with one core host")
            host, = set(scope) - set(fresh)
            leaves.append(LeafPair(host, fresh, True, charge))

        for star in self.stars:
            for arm in star.clauses:
                names = tuple(map(abs, arm))
                if set(names).isdisjoint(star.center):
                    continue
                if len(set(names).intersection(star.center)) != 1:
                    raise ValueError("an ordinary arm must meet one center tip")
                mates = [row for row in star.clauses if row != arm
                         and not set(names).isdisjoint(map(abs, row))]
                mate, = mates
                host, = set(names).intersection(map(abs, mate))
                ends = tuple(abs(v) for v in mate if abs(v) != host)
                forbidden = {abs(v): int(v < 0) for v in mate}
                leaves.append(LeafPair(host, ends, False, forbidden[host],
                                       forbidden[ends[0]] + 2 * forbidden[ends[1]]))
                arms.append(arm)

        self.names = tuple(sorted({v for row, _ in retained + centers for v in row}
                                  | {abs(v) for row in arms for v in row}
                                  | {leaf.host for leaf in leaves}))
        self.index = {v: i for i, v in enumerate(self.names)}
        self.leaves = tuple(leaves)
        leaf_names = tuple(v for leaf in leaves for v in leaf.ends)
        if (len(set(leaf_names)) != len(leaf_names) or not set(leaf_names).isdisjoint(self.names)
                or len({leaf.host for leaf in leaves}) != len(leaves)):
            raise ValueError("expected private leaf pairs on distinct hosts")
        self.all_names = tuple(sorted(self.names + leaf_names))
        self.ordinary_leaves = tuple(leaf for leaf in leaves if not leaf.xor)
        if len(self.ordinary_leaves) != len(arms) or len(arms) != 3 * len(self.stars):
            raise ValueError("expected three ordinary arms and three private clauses per star")
        self.xor_leaves = len(leaves) - len(arms)
        self.columns = [0] * len(self.names)
        self.charges = 0
        self.retained = []
        self.center_scopes = tuple(scope for scope, _ in centers)
        adjacency = [set() for _ in self.names]

        def add_scope(names):
            sites = tuple(self.index[v] for v in names)
            for i in sites:
                adjacency[i].update(sites)
            return set_mask(sites)

        for j, (scope, sign) in enumerate(retained + centers):
            mask = add_scope(scope)
            if j < len(retained):
                self.retained.append((mask, sign))
            for v in scope:
                self.columns[self.index[v]] |= 1 << j
            self.charges |= sign << j
        self.arms = []
        for row in arms:
            mask = add_scope(map(abs, row))
            corner = set_mask(self.index[-v] for v in row if v < 0)
            self.arms.append((mask, corner))
        self.ports = tuple(tuple(sorted(ns - {i})) for i, ns in enumerate(adjacency))
        pins = {} if leaf_pins is None else dict(leaf_pins)
        if not set(pins) <= set(leaf_names) or any(b not in (0, 1) for b in pins.values()):
            raise ValueError("expected binary values on private leaf names")
        self.options = []
        # Key 1 is a forced unit cost. Keys 2 and 4 lose one available leaf corner.
        groups = {k: [0, 0] for k in (1, 2, 4)}
        self.base_completions = 1
        self.free_xors = 0
        for leaf in leaves:
            allowed = tuple(x for x in range(4) if all(
                v not in pins or ((x >> j) & 1) == pins[v] for j, v in enumerate(leaf.ends)))
            self.options.append(allowed)
            size = len(allowed)
            if leaf.xor and size > 1:
                self.free_xors += 1
                self.base_completions *= size // 2
                continue
            self.base_completions *= size
            if not leaf.xor and leaf.corner not in allowed:
                continue
            bad = 1 ^ (allowed[0].bit_count() % 2) ^ leaf.sign if leaf.xor else leaf.sign
            bit = 1 << self.index[leaf.host]
            groups[size][0] |= bit
            if not bad:
                groups[size][1] |= bit
        self.groups = tuple(groups[k] for k in (1, 2, 4))

    def core_score(self, word):
        """Minimum native loss and exposed two- and four-choice leaf counts."""
        syndrome = self.charges
        support = word
        while support:
            bit = support & -support
            syndrome ^= self.columns[bit.bit_length() - 1]
            support ^= bit
        loss = syndrome.bit_count() + sum((word & mask) == corner for mask, corner in self.arms)
        forced, two, four = (((word ^ good) & mask).bit_count() for mask, good in self.groups)
        return loss + forced, two, four

    def weight(self, word, t=COLD):
        loss, two, four = self.core_score(word)
        return (self.base_completions * (1+t) ** self.free_xors * t ** loss
                * ((1+t)/2) ** two * ((3+t)/4) ** four)

    def minimum_count(self, core):
        _, two, four = self.core_score(core)
        return (self.base_completions // (2 ** two * 4 ** four)) * 3 ** four

    def complete(self, core, rng, t=COLD):
        """Sample all named leaves conditionally and return bits in all_names order."""
        bits = {v: (core >> i) & 1 for i, v in enumerate(self.names)}
        for leaf, allowed in zip(self.leaves, self.options):
            masses = [t ** leaf.cost(bits[leaf.host], word) for word in allowed]
            number = allowed[weighted_index(masses, rng)]
            for j, v in enumerate(leaf.ends):
                bits[v] = (number >> j) & 1
        return tuple(bits[v] for v in self.all_names)


class ColdMixedPhases:
    """Four exact charts on the stated homogeneous expansion promise."""

    def __init__(self, sheet):
        self.sheet = sheet
        self.n = len(sheet.names)
        if max(map(len, sheet.ports), default=0) > 48:
            raise ValueError("expected core interaction degree at most 48")
        solution = solve_rows(sheet.retained, self.n)
        if solution is None:
            raise ValueError("inconsistent exterior core signs")
        origin, basis = solution
        directions = [d for d in basis if d]
        if len(directions) != 2:
            raise ValueError("expected a two-dimensional exterior kernel")
        a, b = directions
        self.gauges = (0, a, b, a ^ b)
        if any(3 * d.bit_count() != 2 * self.n for d in self.gauges[1:]):
            raise ValueError("expected three equal core classes")
        self.centers = tuple(sorted(origin ^ d for d in self.gauges))
        self.scales = tuple(sheet.weight(c) for c in self.centers)
        self.activities = tuple(self._activity(c) for c in self.centers)

    def _activity(self, center):
        base_loss, base_two, base_four = self.sheet.core_score(center)

        def activity(component):
            delta = set_mask(component)
            if any((delta ^ flip).bit_count() < len(component) for flip in self.gauges):
                return Q(0)
            loss, two, four = self.sheet.core_score(center ^ delta)
            weight = (COLD ** (loss - base_loss) * ((1 + COLD)/2) ** (two - base_two)
                      * ((3 + COLD)/4) ** (four - base_four))
            if weight > ENVELOPE ** len(component):
                raise ValueError("core violates the activity promise on this component")
            return weight
        return activity

    def nearest(self, word):
        return min(self.centers, key=lambda center: (word ^ center).bit_count())

    def minimum(self):
        """Return the native minimum loss and the exact number of full minimizing words."""
        opt = min(self.sheet.core_score(c)[0] for c in self.centers)
        count = 0
        for center in self.centers:
            if self.sheet.core_score(center)[0] == opt:
                count += self.sheet.minimum_count(center)
        return opt, count

    def draw_core(self, rng):
        while True:
            index = choose_chart(self.sheet.ports, self.activities, self.scales, rng)
            center = self.centers[index]
            defects = perfect_gas(self.sheet.ports, self.activities[index], ENVELOPE, rng)
            core = center ^ set_mask(v for component in defects for v in component)
            if self.nearest(core) == center:
                return core

    def draw(self, rng):
        return self.sheet.complete(self.draw_core(rng), rng)

    def partition_interval(self, epsilon):
        """Absolute native count bracket of relative width at most epsilon."""
        if not 0 < epsilon <= 1:
            raise ValueError("relative error must be in (0,1]")
        reject = Q(1, 1 << (40 * self.n))
        if epsilon < 8 * reject:
            exact = sum(self.sheet.weight(x) for x in range(1 << self.n))
            return exact, exact
        budget = 0
        while 16*self.n * Q(1, 1 << (26 + 14*budget)) > epsilon:
            budget += 1
        lower = upper = 0
        for scale, activity in zip(self.scales, self.activities):
            a, b = partition_bounds(self.sheet.ports, activity, budget)
            lower += scale * a
            upper += scale * b
        return (1-reject) * lower, upper
