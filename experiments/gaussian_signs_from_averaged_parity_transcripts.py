"""Build the exact averaged exterior matrix for separated pins aligned to a supplied word."""

from collections import defaultdict
from fractions import Fraction
from math import isqrt, sqrt

from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def separated_classes(groups):
    """A color can include at most one exterior from each pivot's entire neighborhood."""
    owners = defaultdict(set)
    for pivot, rows in groups.items():
        for _, a, b in rows:
            owners[abs(a)].add(pivot)
            owners[abs(b)].add(pivot)
    used = defaultdict(set)
    classes = []
    for name, neighbors in sorted(owners.items()):
        forbidden = set().union(*(used[p] for p in neighbors))
        color = 0
        while color in forbidden:
            color += 1
        if color == len(classes):
            classes.append([])
        classes[color].append(name)
        for pivot in neighbors:
            used[pivot].add(color)
    return tuple(tuple(block) for block in classes)


def prime_at_least(n):
    q = max(2, n)
    while any(q % d == 0 for d in range(2, isqrt(q) + 1)):
        q += 1
    return q


class AveragedExteriorPins:
    """Exact rational matrix and hard-record menu. Gaussian draws use floating point."""

    def __init__(self, rows, guide, cap, activity=1):
        rows = tuple(tuple(row) for row in rows)
        all_sites = {abs(v) for row in rows for v in row}
        groups = role_rows(rows, all_sites - guide.keys())
        self.rows = tuple(row for star in groups.values() for row in star)
        self.classes = separated_classes(groups)
        self.color = {v: c for c, block in enumerate(self.classes) for v in block}
        if set(guide) != set(self.color) or any(b not in (0, 1) for b in guide.values()):
            raise ValueError("supply a Boolean guide on exactly the exterior names")
        self.guide = dict(guide)
        self.activity = Fraction(activity)
        if type(cap) is not int or not 0 <= cap <= len(guide) or not 0 <= self.activity <= 1:
            raise ValueError("cap must fit the exterior count and activity must lie in [0,1]")
        self.cap = cap
        self.q = prime_at_least(max(cap, max(map(len, self.classes))))
        self.rho = self.activity * Fraction(cap*(cap-1),
                                            len(self.classes)*self.q*(self.q-1))

    def entry(self, left, right):
        if left not in self.color or right not in self.color:
            raise ValueError("unknown exterior name")
        if left == right:
            return Fraction(1)
        if self.color[left] != self.color[right]:
            return Fraction(0)
        return self.rho if self.guide[left] == self.guide[right] else -self.rho

    def records(self):
        """Yield (probability, named pins); identical hard records may occur repeatedly."""
        if self.activity < 1:
            yield 1-self.activity, {}
        if not self.activity:
            return
        weight = self.activity / (2*len(self.classes)*self.q*(self.q-1))
        for block in self.classes:
            for a in range(1, self.q):
                for b in range(self.q):
                    indices = [(a*j+b) % self.q for j in range(self.cap)]
                    sites = [block[i] for i in indices if i < len(block)]
                    for orientation in (0, 1):
                        yield weight, {i: self.guide[i] ^ orientation for i in sites}

    def draw_word(self, rng):
        common = [rng.gauss(0, 1) for _ in self.classes]
        signal = sqrt(self.rho)
        noise = sqrt(1-self.rho)
        anchor = rng.randrange(2)
        exterior = {}
        for site, bit in self.guide.items():
            field = signal*common[self.color[site]] + noise*rng.gauss(0, 1)
            exterior[site] = bit ^ int(field < 0) ^ anchor
        word = optimal_word(self.rows, exterior)
        return word, loss(self.rows, word)


def draw_printed_word(printed, guide, cap, activity, rng):
    """The supplied exterior bits use the received physical names and signs."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed, source_hints=guide)
    canonical = {v: guide[abs(mapping[v])] ^ int(mapping[v] < 0)
                 for row in source for v in map(abs, row) if abs(mapping[v]) in guide}
    if len(canonical) != len(guide):
        raise ValueError("the guide contains an unknown physical source name")
    model = AveragedExteriorPins(source, canonical, cap, activity)
    raw, score = model.draw_word(rng)
    return _physical_word(printed, source, decorated, mapping, raw, score), score

