"""Select one legal evaluation on a whole tuple of received ternary SAT scopes."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
from random import Random

import networkx as nx

from odd_right_labels_for_conditioned_folded_sat_queries import local_word
from partial_three_shore_sat_words_from_received_cell_choices import recover_cell_choices, word_for_cell_matching
from projected_clause_labels_on_the_compact_sat_source import gain_coefficients, power_enclosure
from recovering_signed_five_row_paths import recover_printed_junctions


class TuplePointMenu:
    def __init__(self, first, second):
        self.tables = (first, second)
        self.model = first.cells.model.source.labels
        self.failed = tuple(frozenset(s for s,v in t.labels.items() if local_word(s,t.word) != v)
                            for t in self.tables)
        if any(len(s) != 2 for s in self.failed) or not self.failed[0].isdisjoint(self.failed[1]):
            raise ValueError("need two repaired tables with disjoint pairs of failed scopes")

    @classmethod
    def from_numbered(cls, printed, trials=32):
        source, decorated, mapping = recover_printed_junctions(printed)
        cells = recover_cell_choices(source)
        matching = nx.max_weight_matching(cells.graph, maxcardinality=True)
        first = word_for_cell_matching(cells, matching)
        failed = {s for s,v in first.labels.items() if local_word(s,first.word) != v}
        if len(failed) != 2:
            raise ValueError("the first maximum matching must give a two-defect word")
        graph = cells.graph.copy()
        for seed in range(trials):
            rng = Random(seed)
            for a,b in graph.edges:
                graph[a][b]["weight"] = rng.randrange(10**8)
            alternative = nx.max_weight_matching(graph, maxcardinality=True)
            second = word_for_cell_matching(cells, alternative)
            other = {s for s,v in second.labels.items() if local_word(s,second.word) != v}
            if len(other) == 2 and failed.isdisjoint(other):
                return cls(first,second), source, decorated, mapping
        raise ValueError("the tried public tie orders did not give disjoint failed scopes")

    def choice(self, scopes):
        difference = sum((s in self.failed[0]) - (s in self.failed[1]) for s in scopes)
        return int(difference > 0)

    def point(self, scopes):
        labels = self.tables[self.choice(scopes)].labels
        return tuple(labels[s] for s in scopes)


@dataclass(frozen=True)
class ProjectionCounts:
    sites: int
    # Rows and columns denote differences -1,0,1 in the two received tuples.
    diagonal: tuple
    mixed: int
    # Sitewise scalar products for (table 0/0, 1/1, 0/1), squared before averaging.
    gram: tuple


def projection_counts(menu):
    uses = defaultdict(list)
    for scope, weight in menu.model.weights.items():
        for v in scope:
            uses[v].extend([scope]*weight)
    kernels = [[[0]*3 for _ in range(3)] for _ in menu.tables]
    gram = [[0]*3 for _ in range(3)]
    mixed = 0
    for site, scopes in uses.items():
        if len(scopes) != 5:
            raise ValueError("the coupled experiment requires five occurrences at each old site")
        bits = [[(tab.labels[s] >> s.index(site)) & 1 for s in scopes] for tab in menu.tables]
        overlaps = [sum(x == y for x in left for y in right)
                    for left,right in ((bits[0],bits[0]), (bits[1],bits[1]), (bits[0],bits[1]))]
        mixed += overlaps[2]
        for i,j in product(range(3), repeat=2):
            gram[i][j] += overlaps[i]*overlaps[j]
        steps = [1 + (s in menu.failed[0]) - (s in menu.failed[1]) for s in scopes]
        for k, values in enumerate(bits):
            for i,j in product(range(5), repeat=2):
                if values[i] == values[j]:
                    kernels[k][steps[i]][steps[j]] += 1
    packed = tuple(tuple(tuple(row) for row in k) for k in kernels)
    return ProjectionCounts(len(uses), packed, mixed, tuple(tuple(row) for row in gram))


@cache
def winning_counts(kernel, option, steps, threshold):
    """Integer counts with exactly t nonzero increments in the two signed occurrence counts."""
    moves = [(i-1,j-1,kernel[i][j]) for i,j in product(range(3), repeat=2)
             if (i,j) != (1,1) and kernel[i][j]]
    counts = {(0,0): 1}
    ans = []
    for t in range(steps+1):
        ans.append(sum(w for (a,b),w in counts.items()
                       if (a > threshold) == option and (b > threshold) == option))
        if t < steps:
            nxt = defaultdict(int)
            for (a,b),weight in counts.items():
                for x,y,n in moves:
                    nxt[a+x,b+y] += weight*n
            counts = nxt
    return ans


def selected_mass(kernel, option, u, denominator, *, threshold=0, terms=86):
    t = min(terms,u)
    staying = kernel[1][1]
    moving = sum(map(sum,kernel)) - staying
    if staying <= 0:
        raise ValueError("the certified expansion requires a positive unchanged count")
    base_lo, base_hi = power_enclosure(Fraction(staying,denominator), u, 192)
    weights = winning_counts(kernel, option, t, threshold)
    numerator = sum(comb(u,j)*w*staying**(t-j) for j,w in enumerate(weights))
    kept = Fraction(numerator,staying**t)
    tail = Fraction(0)
    if t < u:
        ratio = Fraction((u-t-1)*moving,(t+2)*staying)
        if ratio >= 1:
            raise ValueError("increase the truncation past the active-count mean")
        tail = comb(u,t+1)*Fraction(moving,staying)**(t+1)/(1-ratio)
    return base_lo*kept, base_hi*(kept+tail)


def folded_bounds(counts, u, *, eta=Fraction(1,2**25), threshold=0):
    denominator = 25*counts.sites
    same = [selected_mass(k, i, u, denominator, threshold=threshold)
            for i,k in enumerate(counts.diagonal)]
    mixed_upper = power_enclosure(Fraction(counts.mixed, denominator), u, 120)[1]
    collision = (sum(lo for lo,_ in same), sum(hi for _,hi in same)+2*mixed_upper)
    fourth = Fraction(0)
    multipliers = (1,1,2)
    for i,j in product(range(3), repeat=2):
        q = Fraction(counts.gram[i][j],625*counts.sites)
        fourth += 3*multipliers[i]*multipliers[j]*power_enclosure(q,u,132)[1]
    h, gain = gain_coefficients()
    # Bernstein enclosure of the residual after taking the term linear in b^2.
    residual = max(sum(-gain[j+1]*Fraction(comb(i,j),comb(13,j)) for j in range(i+1))
                   for i in range(14))
    upper = h-gain[0]*collision[0]+residual*fourth+55*eta
    lower = h-gain[0]*collision[1]-55*eta-eta**2/(4*(1-eta))
    return collision, fourth, (lower,upper)
