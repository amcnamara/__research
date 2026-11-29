"""Checks on actual shared masks in the folded right-pair test."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

import networkx as nx

from check_visible_questions_in_the_folded_pivot_test import (
    all_subsets, decoded_game, folded_column, set_bits, walsh,
)


FORBIDDEN = tuple(range(5))
# (forbidden ternary label, selected variable, sign attached to the product)
SETTINGS = ((0, 0, -1), (0, 1, 1), (1, 0, 1), (2, 1, 1))
DENOM = 65


def signed(axis, sign):
    return tuple(sign * entry for entry in axis)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def addressed_graph():
    graph = nx.Graph()
    translations = []
    for missing, selected, sign in SETTINGS:
        domain = 255 ^ (1 << missing)
        top = domain.bit_length() - 1
        face = domain ^ (1 << top)
        shift = sum(1 << y for y in range(8) if domain >> y & 1 and not (y >> selected & 1))
        assert not shift >> top and shift & face == shift
        translations.append(shift)
        for mask in all_subsets(face):
            partner = mask ^ shift
            if mask < partner:
                assert not graph.has_edge(mask, partner)
                graph.add_edge(mask, partner, sign=sign)
    assert translations == [84, 50, 85, 51] and graph.number_of_edges() == 128
    return graph


def component_strategies(graph, counts):
    vectors = {mask: (DENOM, 0) for mask in range(256)}
    signs = {mask: 1 for mask in range(256)}
    for comp in nx.connected_components(graph):
        sub = graph.subgraph(comp)
        core = nx.k_core(sub, k=2)
        x, y = sorted(v for v in core if core.degree(v) == 3)
        middle = sorted(set(core) - {x, y})
        leaves = sorted(comp - set(core))
        assert len(middle) == 3 and len(leaves) == 2 and sub.number_of_edges() == 8
        paths = Counter()
        vectors[x], vectors[y] = (65, 0), (-39, 52)
        for v in middle:
            assert set(core.neighbors(v)) == {x, y}
            ax, ay = core[v][x]["sign"], core[v][y]["sign"]
            paths[ax * ay] += 1
            vectors[v] = signed((25, 60) if ax == ay else (60, -25), ax)
        assert paths == {-1: 2, 1: 1}
        for v in leaves:
            w, = sub.neighbors(v)
            assert w in core
            vectors[v] = signed(vectors[w], sub[v][w]["sign"])
        nodes = sorted(comp)
        best = -9
        for tail in product((-1, 1), repeat=len(nodes) - 1):
            trial = dict(zip(nodes, (1, *tail)))
            score = sum(s * trial[i] * trial[j] for i, j, s in sub.edges(data="sign"))
            if score > best:
                best = score
                signs.update(trial)
            counts["complete scalar assignments up to overall sign on a component"] += 1
        assert best == 6
        vector_score = sum(s * dot(vectors[i], vectors[j]) for i, j, s in sub.edges(data="sign"))
        assert F(vector_score, DENOM**2) == F(84, 13)
        counts["seven-vertex common-address components"] += 1
    assert all(dot(v, v) == DENOM**2 for v in vectors.values())
    return vectors, signs


def correlation_law(raw, noise, counts, verify_decoder):
    tables, right = {}, {}
    addressed = Counter()
    for missing in FORBIDDEN:
        labels = tuple(y for y in range(8) if y != missing)
        tags, shared = folded_column({m: m + 1 for m in range(256)}, labels)
        addressed.update(shared)
        column = [signed(raw[abs(tag) - 1], 1 if tag > 0 else -1) for tag in tags]
        # Walsh expansion of the two actual vector coordinates with exact rational weights.
        coords = list(zip(*(walsh(axis) for axis in zip(*column))))
        weights = {beta: dot(v, v) / DENOM**2 for beta, v in enumerate(coords) if dot(v, v)}
        assert sum(weights.values()) == 1 and all(b.bit_count() % 2 for b in weights)
        local = Counter()
        for beta, mass in weights.items():
            for i in set_bits(beta):
                local[labels[i]] += mass / beta.bit_count()
        assert local[missing] == 0 and sum(local.values()) == 1
        right[missing] = local
        pairs = []
        for shift in range(128):
            actual = F(sum(dot(o, column[g ^ shift]) for g, o in enumerate(column)), 128 * DENOM**2)
            assert actual == sum(m * (-1)**((beta & shift).bit_count()) for beta, m in weights.items())
            pairs.append(actual)
            counts["full signed-mask autocorrelations"] += 1
        for selected in range(3):
            projection = tuple((y >> selected) & 1 for y in labels)
            direct = []
            for f in range(4):
                forced = sum(1 << i for i, x in enumerate(projection) if f >> x & 1)
                optional = 127 ^ forced
                direct.append(sum(pairs[forced | m] * noise**m.bit_count()
                                  * (1 - noise)**(optional ^ m).bit_count()
                                  for m in all_subsets(optional)))
            entries = []
            reconstructed = [F(0) for _ in range(4)]
            for beta, mass in weights.items():
                fibers = Counter(projection[i] for i in set_bits(beta))
                kernel = [prod((-1)**k if f >> x & 1 else (1 - 2*noise)**k
                               for x, k in fibers.items()) for f in range(4)]
                for f, value in enumerate(kernel):
                    reconstructed[f] += mass * value
                entries.append((beta.bit_count(), mass, sum(1 << x for x in fibers), walsh(kernel)))
            assert reconstructed == direct
            counts["literal conditional products reconstructed by one clause-side distribution"] += 4
            tables[missing, selected] = tuple(direct), entries
    assert max(addressed.values()) == len(FORBIDDEN)
    if verify_decoder:
        counts["two-prover cutoff checks"] += decoded_game(
            tables, right, 2, lambda r, u: ((0, F(1 + (r + u) % 3, 5)),
                                             (1, F(4 - (r + u) % 3, 5))))
    return sum(sign * tables[r, u][0][1] for r, u, sign in SETTINGS) / 4


def projective_control(vectors, counts):
    for first, second in product(set(vectors.values()), repeat=2):
        rho = F(dot(first, second), DENOM**2)
        for state in ((0, 0), (65, 0), (-39, 52)):
            mean = F(dot(first, state), DENOM**2)
            outcomes = {(s, t): (1 + s * mean) * (1 + s * t * rho) / 4
                        for s, t in product((-1, 1), repeat=2)}
            assert min(outcomes.values()) >= 0 and sum(outcomes.values()) == 1
            assert sum(s * t * p for (s, t), p in outcomes.items()) == rho
            counts["sequential projective pair laws"] += 1


def contextual_switch(counts):
    for size in range(1, 6):
        for forbidden in combinations(range(8), size):
            allowed = sorted(set(range(8)) - set(forbidden))
            assert any((a ^ b).bit_count() >= 2 for a, b in combinations(allowed, 2))
            counts["proper ternary scope sign sets"] += 1
    # In the five-clause control both labels satisfy every clause on the scope.
    a, b = 5, 6
    assert a not in FORBIDDEN and b not in FORBIDDEN and (a ^ b).bit_count() == 2
    e = F(1, 8)
    for u in range(1, 4):
        total = 0
        for selected in product(range(3), repeat=u):
            xa, xb = [sum(((word >> j) & 1) << i for i, j in enumerate(selected))
                      for word in (a, b)]
            for f in range(1 << (1 << u)):
                chosen = xa if f >> xa & 1 else xb
                total += -1 if f >> chosen & 1 else 1 - 2*e
                counts["contextual one-bit sign choices on full left tables"] += 1
        assert -total / (3**u * 2**(2**u)) == e + (1-e)*(1-F(1, 3**u))/2


def main():
    counts = Counter()
    vectors, signs = component_strategies(addressed_graph(), counts)
    scalar = {mask: (DENOM * s, 0) for mask, s in signs.items()}
    for e in (F(0), F(1, 8), F(1, 32), F(1, 1024)):
        vec = correlation_law(vectors, e, counts, e != 0)
        classic = correlation_law(scalar, e, counts, False)
        assert abs(vec - F(21, 26)) <= 7 * e
        assert abs(classic - F(3, 4)) <= 7 * e
        if e == 0:
            assert (vec, classic) == (F(21, 26), F(3, 4))
    delta = F(1, 32)
    ratio = delta**71 / 2**35
    mean_noise = sum(delta * ratio**i for i in range(32)) / 32
    assert mean_noise < F(1, 1000) and F(3, 52) - 14 * mean_noise > F(1, 25)
    projective_control(vectors, counts)
    contextual_switch(counts)
    for name, count in counts.items():
        print(count, name)
    print("Zero-noise scalar optimum 3/4, rational planar score 21/26.")
    print("The complete 32-level signed-score gap exceeds 1/25.")


if __name__ == "__main__":
    main()
