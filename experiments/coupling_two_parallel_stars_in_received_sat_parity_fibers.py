"""Choose signed coordinate bijections for one or two weighted native SAT stars."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

import networkx as nx

from coupling_disjoint_sat_stars_at_fixed_bundle_parities import MatchedFiberRepair, PairPlan, TWO_FREE


def minimum_bank_assignment(left, right, rows, parity):
    """Optimize a fixed pair of exposed banks containing one demand per coordinate in total."""
    if len(left) != len(right) or len(rows) != len(left) or len(left) < 3:
        raise ValueError("two banks must supply one demand per coordinate on average")
    signed = Counter()
    for i, a, j, b in rows:
        signed[i, j] += 1 if (1 ^ a ^ b) == 0 else -1
    graph = nx.Graph()
    for pair, weight in sorted(signed.items()):
        if weight:
            graph.add_edge(*pair, weight=abs(weight))
    support = set(left)
    mapping = {}
    for i, j in nx.max_weight_matching(graph):
        if i not in support:
            i, j = j, i
        mapping[i] = j
    unused_left = sorted(support - mapping.keys())
    unused_right = sorted(set(right) - set(mapping.values()))
    mapping.update(zip(unused_left, unused_right, strict=True))
    flips = {i: int(signed[i, j] < 0) for i, j in mapping.items()}
    if sum(flips.values()) % 2 != parity:
        slack = min(mapping, key=lambda i: (abs(signed[i, mapping[i]]), i))
        flips[slack] ^= 1
    assignment = tuple((i, mapping[i], flips[i]) for i in sorted(mapping))
    gain = sum((1 - 2 * flip) * signed[i, j] for i, j, flip in assignment)
    return Fraction(len(rows) - gain, 4), assignment


def best_bank_plan(groups, addresses, first, second, parity):
    size = len(first)
    if len(second) != size or size % 2:
        raise ValueError("parallel stars need the same even bundle size")
    left = [i for i, _, _, _ in first]
    right = [j for _, _, j, _ in first]
    best = None
    halves = slice(None, size // 2), slice(size // 2, None)
    for a, b in product(halves, repeat=2):
        rows = first[a] + second[b]
        price, assignment = minimum_bank_assignment(left, right, rows, parity)
        if best is None or price < best.price:
            best = PairPlan(groups, addresses, assignment, tuple(rows), price)
    return best


class ParallelFiberRepair(MatchedFiberRepair):
    def compared_words(self, physical):
        """Return the lower-scoring complete word and both measured candidates, sharing the parse."""
        coupled = self.repair(physical)
        original = self._repair(physical, super().pair_plans)
        return min((coupled, original), key=lambda result: result.loss), coupled, original

    def pair_plans(self, parity):
        by_pair = defaultdict(list)
        for k, (u, v) in enumerate(self.named.rosters):
            if u in self.named.free and v in self.named.free:
                by_pair[u, v].append(k)
        graph = nx.Graph()
        for (u, v), keys in by_pair.items():
            if len(keys) == 1:
                plan = self.single_plan(keys[0], parity)
            elif len(keys) == 2:
                first, second = keys
                plan = best_bank_plan((u, v), tuple(keys), self.rows[first], self.rows[second],
                                      parity[u] ^ parity[v])
            else:
                continue
            savings = len(keys) * TWO_FREE - plan.price
            integer_price = savings * (1 << 60)
            if integer_price.denominator != 1:
                raise ArithmeticError("unexpected matching-weight denominator")
            graph.add_edge(u, v, weight=int(integer_price), plan=plan)
        matching = nx.max_weight_matching(graph)
        return tuple(sorted((graph[u][v]["plan"] for u, v in matching), key=lambda item: item.groups))
