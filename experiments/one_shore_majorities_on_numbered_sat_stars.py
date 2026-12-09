"""Choose signed majorities from the recovered exterior rows and score both native words."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

import networkx as nx

from critical_bias_of_independent_exterior_components import bank_cost, sign_average
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


@lru_cache(maxsize=8192)
def integer_tails(probabilities):
    """Numerators of the independent bank tails over one shared denominator."""
    masses = [1]
    denominator = 1
    for probability in probabilities:
        hits, total = probability.as_integer_ratio()
        other = total - hits
        masses = [other*same + hits*previous for same, previous in zip(masses+[0], [0]+masses)]
        denominator *= total
    for i in range(len(masses)-2, 0, -1):
        masses[i] += masses[i+1]
    return masses[1:], denominator


def priced_banks(banks):
    (a, p), (b, q) = [integer_tails(tuple(sorted(bank))) for bank in banks]
    return Fraction(sum(x*y for x,y in zip(a,b)), p*q)


class ShoreMajority:
    """Different rows of a pivot must use disjoint fair root sets in the chosen direction."""

    def __init__(self, rows):
        graph = nx.Graph()
        by_pivot = defaultdict(list)
        for p, a, b in rows:
            u, v = abs(a), abs(b)
            if u == v or graph.has_edge(u, v):
                raise ValueError("exterior edges must be simple")
            graph.add_edge(u, v, difference=1 ^ (a < 0) ^ (b < 0), pivot=abs(p))
            by_pivot[abs(p)].append((p, a, b))
        if not graph or by_pivot.keys() & graph.nodes:
            raise ValueError("expected nonempty separate pivot and exterior roles")
        if any(len(star) != 30 or sum(p > 0 for p, _, _ in star) != 15 or
               len({abs(x) for _, a, b in star for x in (a, b)}) != 60
               for star in by_pivot.values()):
            raise ValueError("each pivot needs fifteen rows per sign on sixty distinct sites")
        if not nx.is_bipartite(graph):
            raise ValueError("the exterior graph must be bipartite")
        colors = nx.bipartite.color(graph)
        self.votes = {}
        self.left = set()
        self.graph = graph
        for component in nx.connected_components(graph):
            options = []
            for color in (0, 1):
                voters = sorted(v for v in component if colors[v] == color)
                used = defaultdict(set)
                for v in voters:
                    neighbors = graph[v].keys()
                    for u in neighbors:
                        pivot = graph[v][u]["pivot"]
                        if not used[pivot].isdisjoint(neighbors):
                            break
                        used[pivot].update(neighbors)
                    else:
                        continue
                    break
                else:
                    options.append((max(graph.degree(v) for v in voters), voters))
            if not options:
                raise ValueError("both shores have overlapping root neighborhoods at a pivot")
            _, voters = min(options)
            self.left.update(component.difference(voters))
            for v in voters:
                self.votes[v] = tuple((u, graph[v][u]["difference"]) for u in sorted(graph[v]))
        self.stars = {}
        self.influence = defaultdict(dict)
        for pivot, rows_here in by_pivot.items():
            banks = [[], []]
            for p, a, b in rows_here:
                if abs(a) not in self.left:
                    a, b = b, a
                v = abs(b)
                position = (int(p < 0), len(banks[p < 0]))
                banks[p < 0].append((abs(a), int(a < 0), v, int(b < 0)))
                for u, _ in self.votes[v]:
                    self.influence[u][pivot] = position
                if len(self.votes[v]) % 2 == 0:
                    self.influence[v][pivot] = position
            self.stars[pivot] = banks
        self.seeds = sorted(self.left) + sorted(set(self.influence).difference(self.left))

    def row_probability(self, row, pins, flip):
        u, left_false, v, right_false = row
        left_false ^= flip
        right_false ^= flip
        if u in pins and pins[u] != left_false:
            return Fraction(0)
        total = free = 0
        for neighbor, difference in self.votes[v]:
            bit = left_false if neighbor == u else pins.get(neighbor)
            if bit is None:
                free += 1
            else:
                total += 2 * (bit ^ difference) - 1
        tie = 2 * pins[v] - 1 if v in pins else 0
        mean = sign_average(total, free, 0, tie)
        return (1 + (2 * right_false - 1) * mean) / (2 if u in pins else 4)

    def star_cost(self, pivot, pins):
        banks = self.stars[pivot]
        return tuple(bank_cost(*(tuple(sorted(self.row_probability(row, pins, flip)
                                              for row in bank)) for bank in banks))
                     for flip in (0, 1))

    def exterior(self, pins):
        word = {u: pins[u] for u in self.left}
        for v, votes in self.votes.items():
            total = sum(2 * (word[u] ^ difference) - 1 for u, difference in votes)
            word[v] = int(total > 0) if total else pins[v]
        return word

    def fill(self, *, balanced=False):
        pins = {}
        rates = {p: [[[self.row_probability(row, pins, flip) for row in bank] for bank in banks]
                     for flip in (0, 1)] for p,banks in self.stars.items()}
        prices = {p: tuple(priced_banks(banks) for banks in orientations)
                  for p,orientations in rates.items()}
        totals = tuple(map(sum, zip(*prices.values())))
        initial = totals[0]
        if initial != totals[1]:
            raise ArithmeticError("complementary fair laws have different means")
        for seed in self.seeds:
            pins[seed] = 0
            zero = {}
            former = {}
            for p, (side, index) in self.influence[seed].items():
                before = []
                for flip, banks in enumerate(rates[p]):
                    before.append(banks[side][index])
                    banks[side][index] = self.row_probability(self.stars[p][side][index], pins, flip)
                former[p] = before
                zero[p] = tuple(priced_banks(banks) for banks in rates[p])
            changes = [sum(cost[k] - prices[p][k] for p, cost in zero.items()) for k in (0, 1)]
            options = [tuple(t + sign * d for t, d in zip(totals, changes)) for sign in (1, -1)]
            def key(costs):
                if balanced:
                    return sum(max(0, t - initial)**2 for t in costs), max(costs), sum(costs)
                return sum(costs), max(costs)
            bit = int(key(options[1]) < key(options[0]))
            pins[seed] = bit
            for p, value in zero.items():
                if bit:
                    side, index = self.influence[seed][p]
                    for prior, banks in zip(former[p], rates[p]):
                        banks[side][index] = 2*prior-banks[side][index]
                    prices[p] = tuple(2*x-y for x,y in zip(prices[p],value))
                else:
                    prices[p] = value
            totals = options[bit]
        if any(t.denominator != 1 for t in totals):
            raise ArithmeticError("the fully pinned cost must be integral")
        if not balanced and sum(totals) > 2 * initial:
            raise ArithmeticError("the sum of the two conditional means increased")
        sensitivity = sum(len(stars)**2 for stars in self.influence.values())
        if balanced and 2 * sum(max(0, t - initial)**2 for t in totals) > sensitivity:
            raise ArithmeticError("the positive squared deviations exceeded the exposure bound")
        return self.exterior(pins), tuple(map(int, totals)), initial, sensitivity


def majority_numbered_pair(printed):
    """Accept only numbered clauses, fit both orientations, complete and verify the named bits."""
    printed = tuple(printed)
    raw, decorated = record_from_native(printed)
    model = ShoreMajority(raw.rows)
    candidates = []
    for balanced in (False, True):
        bits, scores, mean, exposure = model.fill(balanced=balanced)
        key = sum(16*c >= 45*len(model.stars) for c in scores), max(scores), sum(scores)
        candidates.append((key, bits, scores))
        if key[0] == 0:
            break
    _, bits, scores = min(candidates, key=lambda item: item[0])
    names = {abs(v): abs(v) for row in printed for v in row}
    stars = {s.pivot: raw.rows[30*i:30*i+30] for i, s in enumerate(raw.stars)}
    words = tuple(complete_literal_word(printed, raw.rows, decorated, names, stars,
                                        {v: bit ^ flip for v, bit in bits.items()})
                  for flip in (0, 1))
    if tuple(cost for _, cost in words) != scores:
        raise ArithmeticError("fitted score differs from the completed native word")
    return words, mean, exposure
