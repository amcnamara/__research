"""Price and derandomize actual independent-site repairs of a signed mixed Gram."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

import networkx as nx

from gaussian_witnesses_on_signed_ordinary_triples import loss
from mixed_nae_rounding_at_the_original_clause_cutoff import constraints
from protected_literal_witness import source_rows
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def signed_gains(rows, word):
    """Net decrease in old failed clauses when one named bit is flipped."""
    gains = Counter()
    for row in rows:
        true = [abs(v) for v in row if word[abs(v)] == (v > 0)]
        if not true:
            gains.update(map(abs, row))
        elif len(true) == 1:
            gains[true[0]] -= 1
    return gains


def apply_independent(rows, word, pivots):
    pivots = set(pivots)
    if any(sum(abs(v) in pivots for v in row) > 1 for row in rows):
        raise ValueError("two repair sites share an original clause")
    gains = signed_gains(rows, word)
    after = {v: bit ^ (v in pivots and gains[v] > 0) for v, bit in word.items()}
    saved = sum(max(0, gains[v]) for v in pivots)
    if loss(rows, word) - loss(rows, after) != saved:
        raise ArithmeticError("one-site gains did not add on the actual source")
    return after, saved


def repair_covariance_chain(rows, word):
    """Choose a bridge-free part of each complete block and charge every repaired pad."""
    degree = Counter(abs(v) for row in rows for v in row)
    bridges = [row for row in rows if any(degree[abs(v)] == 1 for v in row)]
    if any(sum(degree[abs(v)] == 1 for v in row) != 1 for row in bridges):
        raise ValueError("expected exactly one private site in each bridge")
    blocked = {abs(v) for row in bridges for v in row}
    graph = nx.Graph()
    for row in rows:
        if all(degree[abs(v)] > 1 for v in row):
            graph.add_edges_from(combinations(map(abs, row), 2))
    gains = signed_gains(rows, word)
    pivots = {v for v in blocked if degree[v] == 1}
    for component in nx.connected_components(graph):
        local = graph.subgraph(component)
        parts = list(nx.connected_components(nx.complement(local)))
        if len(parts) != 3 or any(local.subgraph(p).number_of_edges() for p in parts):
            raise ValueError("expected complete tripartite primary scopes")
        eligible = [p for p in parts if p.isdisjoint(blocked)]
        if not eligible:
            raise ValueError("no primary part avoids the bridges")
        pivots.update(max(eligible, key=lambda p: sum(max(0, gains[v]) for v in p)))
    return apply_independent(rows, word, pivots)


def orthogonal_frames(rows):
    """Construct one feasible common Gram by covering all triangles by disjoint oppositions."""
    tests, reference = constraints(rows)
    triangles = [row for row in tests if len(row) == 3]
    pairs = defaultdict(Counter)
    for triangle in triangles:
        for u, v in combinations(triangle, 2):
            edge = tuple(sorted((abs(u), abs(v))))
            pairs[edge][int((u > 0) == (v > 0))] += 1
    graph = nx.Graph()
    for (u, v), prices in pairs.items():
        weight, parity = max((count, p) for p, count in prices.items())
        graph.add_edge(u, v, weight=weight, parity=parity)
    matching = nx.max_weight_matching(graph)
    if sum(graph[u][v]["weight"] for u,v in matching) != len(triangles):
        return None
    frames = {abs(v): (abs(v), 0) for row in rows for v in row}
    frames[reference] = reference, 0
    for u, v in matching:
        if v == reference:
            u, v = v, u
        frames[v] = u, graph[u][v]["parity"]
    residual = []
    for row in tests:
        if len(row) == 3:
            continue
        translated = []
        for lit in row[:-1]:
            root, offset = frames[abs(lit)]
            translated.append(-root if (lit < 0) ^ offset else root)
        roots = set(map(abs, translated))
        if len(roots) != 3 or reference in roots:
            return None
        residual.append(tuple(translated))
    in_triangles = {abs(v) for row in triangles for v in row}
    return frames, reference, residual, in_triangles


def false_quarters(pair, fixed):
    quarters = 4
    for literal in pair:
        v = abs(literal)
        if v not in fixed:
            quarters //= 2
        elif fixed[v] == (literal > 0):
            return 0
    return quarters


@lru_cache(maxsize=8192)
def tail_numerators(quarters):
    """Integer tail counts for independent critical rows; each trial has four equiprobable atoms."""
    distribution = [1]
    for count in quarters:
        out = [0] * (len(distribution) + 1)
        for i, ways in enumerate(distribution):
            out[i] += (4 - count) * ways
            out[i+1] += count * ways
        distribution = out
    tails = []
    total = 0
    for ways in reversed(distribution[1:]):
        total += ways
        tails.append(total)
    return tuple(reversed(tails))


def expected_minimum(positive, negative):
    a = tail_numerators(tuple(sorted(positive)))
    b = tail_numerators(tuple(sorted(negative)))
    return Fraction(sum(u*v for u,v in zip(a,b)), 4**(len(a)+len(b)))


@dataclass
class RepairPlan:
    rows: tuple
    frames: dict
    reference: int
    stars: dict
    remaining: list

    def price(self, key, fixed):
        kind, index = key
        if kind == "row":
            row = self.remaining[index]
            if any(abs(v) in fixed and fixed[abs(v)] == (v > 0) for v in row):
                return Fraction()
            return Fraction(1, 2**sum(abs(v) not in fixed for v in row))
        positive, negative = self.stars[index]
        return expected_minimum([false_quarters(pair,fixed) for pair in positive],
                                [false_quarters(pair,fixed) for pair in negative])

    def finish(self, fixed):
        # Optimal pivot values are the majority signs among critical original rows.
        bits = dict(fixed)
        for v, (positive, negative) in self.stars.items():
            a = sum(false_quarters(pair,bits) > 0 for pair in positive)
            b = sum(false_quarters(pair,bits) > 0 for pair in negative)
            bits[v] = int(a >= b)
        return {v: bits.get(root, 0) ^ offset for v, (root,offset) in self.frames.items()
                if v != self.reference}

    def deterministic(self):
        dependencies = defaultdict(set)
        for v, sides in self.stars.items():
            for side in sides:
                for pair in side:
                    for literal in pair:
                        dependencies[abs(literal)].add(("star",v))
        for j, row in enumerate(self.remaining):
            for literal in row:
                dependencies[abs(literal)].add(("row",j))
        keys = [("star",v) for v in self.stars] + [("row",j) for j in range(len(self.remaining))]
        fixed = {}
        prices = {key:self.price(key,fixed) for key in keys}
        initial = sum(prices.values(), Fraction())
        for v, affected in dependencies.items():
            previous = sum(prices[key] for key in affected)
            fixed[v] = 0
            left = {key:self.price(key,fixed) for key in affected}
            if sum(left.values()) <= previous:
                prices.update(left)
            else:
                fixed[v] = 1
                for key in affected:
                    prices[key] = 2*prices[key]-left[key]
        word = self.finish(fixed)
        actual = loss(self.rows,word)
        if actual != sum(prices.values()) or actual > initial:
            raise ArithmeticError("conditioned repair price disagrees with the original word")
        return word, actual, initial


def repair_plan(rows, *, degree_limit=29):
    rows = source_rows(rows)
    result = orthogonal_frames(rows)
    if result is None:
        return None
    frames, reference, residual, in_triangles = result
    neighborhoods = defaultdict(list)
    for j, row in enumerate(residual):
        for i, literal in enumerate(row):
            neighbors = row[:i] + row[i+1:]
            neighborhoods[abs(literal)].append((j, literal > 0, neighbors))
    stars, owned = {}, set()
    for v, incidence in sorted(neighborhoods.items(), key=lambda entry: (len(entry[1]), entry[0])):
        if len(incidence) > degree_limit or v in in_triangles or any(j in owned for j, _, _ in incidence):
            continue
        neighbors = {abs(u) for _, _, pair in incidence for u in pair}
        if len(neighbors) != 2 * len(incidence):
            continue
        stars[v] = ([pair for _, positive, pair in incidence if positive],
                    [pair for _, positive, pair in incidence if not positive])
        owned.update(j for j, _, _ in incidence)
    return RepairPlan(rows, frames, reference, stars, [row for j,row in enumerate(residual) if j not in owned])


def construct_printed(printed, *, degree_limit=29):
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    plan = repair_plan(source, degree_limit=degree_limit)
    if plan is None:
        return None
    raw, score, mean = plan.deterministic()
    word = _physical_word(printed,source,decorated,mapping,raw,score)
    return word, score, mean
