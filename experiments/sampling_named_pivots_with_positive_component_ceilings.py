"""Choose actual loss budgets and sample named pivot words on positive-optimum cells."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb

from capped_exterior_cost_profiles import EliminatedCosts, EnumeratedCosts
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def quantile_ceilings(rows, prior=None, *, slack=Fraction(1, 2), half=15, table_limit=12, width=2):
    """Smallest separate ceilings meeting a common activity on the signed incidence graph."""
    model = ExteriorComponents(rows, half)
    prior = (dict.fromkeys(model.pivots, Fraction(1, 2)) if prior is None
             else {p: Fraction(q) for p, q in prior.items()})
    slack = Fraction(slack)
    if not 0 < slack < 1 or set(prior) != model.pivots or any(not 0 < q < 1 for q in prior.values()):
        raise ValueError("positive slack below one and a full-support prior are required")
    owners = defaultdict(set)
    candidates = {}
    for c, local in model.by_component.items():
        if len({abs(p) for p, _, _ in local}) != len(local):
            raise ValueError("each row of a component needs a distinct pivot")
        pairs = [(a, b) for _, a, b in local]
        if len(local) == 1 or named_two_sat(model.sites[c], pairs) is not None:
            continue
        candidates[c] = pairs
        for p, _, _ in local:
            owners[p].add(c)
    degree = {c: len(set().union(*(owners[-p] for p, _, _ in model.by_component[c])))
              for c in candidates}
    activity = Fraction(1, max(2, 1+max(degree.values(), default=0)))
    ceilings = {}
    for c, pairs in candidates.items():
        q = [prior[-p] if p < 0 else 1-prior[p] for p, _, _ in model.by_component[c]]
        upper = (1-slack)*activity*(1-activity)**degree[c]
        lo, hi = -1, len(pairs)
        while hi-lo > 1:
            d = (lo+hi)//2
            law = (EnumeratedCosts(model.sites[c], pairs, d) if len(pairs) <= table_limit
                   else EliminatedCosts(model.sites[c], pairs, width, None, d))
            if law.probability(q) <= upper:
                hi = d
            else:
                lo = d
        ceilings[c] = hi
    return ceilings


def weighted_index(weights, rng):
    target = rng.randrange(sum(weights))
    for i, weight in enumerate(weights):
        if target < weight:
            return i
        target -= weight
    raise ArithmeticError("invalid weighted draw")


@cache
def counts(n):
    return tuple(comb(n, k) for k in range(n+1))


def draw_small_bin(groups, ceiling, rng):
    """Uniform fair activations conditional on at least one small bin."""
    n = len(groups[0])
    coefficients = counts(n)
    good, total = sum(coefficients[:ceiling+1]), 1 << n
    first = weighted_index([(total-good)**j*good*total**(3-j) for j in range(4)], rng)
    active = set()
    for j, group in enumerate(groups):
        if j < first:
            k = 1+ceiling+weighted_index(coefficients[ceiling+1:], rng)
        elif j == first:
            k = weighted_index(coefficients[:ceiling+1], rng)
        else:
            k = weighted_index(coefficients, rng)
        active.update(map(abs, rng.sample(group, k)))
    return active


@dataclass
class CostDraw:
    word: dict
    loss: int
    retries: int


class PairedCornerCells:
    """Recognize four signed bins on each of two opposing received row sets."""
    def __init__(self, rows, *, half=15):
        self.model = ExteriorComponents(rows, half)
        self.padding = {}
        self.profiles = []
        self.members = defaultdict(list)
        self.names = []
        index = {}
        for c, sites in self.model.sites.items():
            local = self.model.by_component[c]
            if len({abs(p) for p, _, _ in local}) != len(local):
                raise ValueError("each contact must be distinct in its component")
            if len(local) == 1:
                _, a, b = local[0]
                self.padding.update({abs(a): int(a > 0), abs(b): int(b > 0)})
                continue
            grouped = defaultdict(list)
            if len(sites) == 2:
                for p, a, b in local:
                    corner = tuple(int(v < 0) for v in sorted((a, b), key=abs))
                    grouped[corner].append(p)
            if len(grouped) != 4:
                easy = named_two_sat(sites, [(a, b) for _, a, b in local])
                if easy is None:
                    raise ValueError("a nontrivial exterior component has a different signed relation")
                self.padding.update(easy)
                continue
            framed = sorted((tuple(sorted(group)), corner) for corner, group in grouped.items())
            key = tuple(group for group, _ in framed)
            if key not in index:
                index[key] = len(self.profiles)
                self.profiles.append(key)
                self.names.append({abs(p): p for group in key for p in group})
            self.members[index[key]].append((c, sites, tuple(corner for _, corner in framed)))
        occurrences = defaultdict(set)
        for i, names in enumerate(self.names):
            for p in names:
                occurrences[p].add(i)
        self.cells = []
        self.ceilings = {}
        for i, names in enumerate(self.names):
            partners = set().union(*(occurrences[p] for p in names)) - {i}
            if len(partners) != 1:
                raise ValueError("each nonconstant profile needs exactly one overlapping partner")
            j, = partners
            if len(names) < len(self.names[j]):
                continue
            u, v = self.profiles[i], self.profiles[j]
            q, remainder = divmod(len(names), 24)
            if not q or remainder or any(len(g) != 6*q for g in u) or any(len(g) != 4*q for g in v):
                raise ValueError("the two four-bin sizes do not have the required ratio")
            if any(names.get(p) != -s for p, s in self.names[j].items()):
                raise ValueError("the smaller profile must use opposite pivot literals")
            if any(len(set(g) & {-p for p in h}) != q for g, h in product(u, v)):
                raise ValueError("the measured bin intersections have different sizes")
            if any(len(self.members[t]) != half for t in (i, j)):
                raise ValueError("the two measured profile multiplicities must equal the half degree")
            self.cells.append((i, j, q))
            for t, cap in ((i, q//4), (j, 4*q-1)):
                self.ceilings.update({c: cap for c, _, _ in self.members[t]})
        if not self.cells or len(self.cells)*2 != len(self.profiles):
            raise ValueError("the nonconstant profiles do not form complete cells")

    def pivot_count(self):
        result = 1 << (len(self.model.pivots)-sum(24*q for _, _, q in self.cells))
        for _, _, q in self.cells:
            d = q//4
            positive = 2**(24*q)-(2**(6*q)-sum(counts(6*q)[:d+1]))**4
            opposed = 2**(8*q)-(2**(2*q)-sum(counts(2*q)[:d+1]))**4
            result *= positive-opposed
        return result

    def draw(self, rng, *, optimum=False):
        word = {}
        retries = 0
        for i, j, q in self.cells:
            if optimum:
                a = set(map(abs, self.profiles[i][0]))
                active = set(map(abs, self.profiles[j][0])) - a
            else:
                while True:
                    active = draw_small_bin(self.profiles[i], q//4, rng)
                    if not active.isdisjoint(self.names[j]):
                        break
                    retries += 1
            word.update({p: int(s < 0) ^ int(p not in active) for p, s in self.names[i].items()})
        for p in self.model.pivots-word.keys():
            word[p] = rng.randrange(2)
        return self.complete(word, retries, ceilings=self.ceilings)

    def complete(self, pivots, retries=0, *, ceilings=None):
        if pivots.keys() != self.model.pivots or any(b not in (0, 1) for b in pivots.values()):
            raise ValueError("a complete binary assignment on the received pivots is required")
        word = {**self.padding, **pivots}
        total = 0
        for i, groups in enumerate(self.profiles):
            values = [sum(word[abs(p)] == (p < 0) for p in group) for group in groups]
            best = min(range(4), key=values.__getitem__)
            for c, sites, corners in self.members[i]:
                if ceilings is not None and values[best] > ceilings[c]:
                    raise ArithmeticError("a received component exceeded its actual loss allowance")
                word.update(zip(sites, corners[best]))
                total += values[best]
        if total != sum(all(word[abs(v)] == (v < 0) for v in row) for row in self.model.rows):
            raise ArithmeticError("four-bin completion changed the measured row loss")
        return CostDraw(word, total, retries)


def native_corner_draw(printed, rng, *, optimum=False):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    result = PairedCornerCells(rows).draw(rng, optimum=optimum)
    result.word = _physical_word(printed, rows, decorated, mapping, result.word, result.loss)
    return result
