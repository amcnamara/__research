"""Check the binomial price, rooted transcripts and switches in the two-scale construction."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

import networkx as nx

from check_local_menus_on_typed_signed_stars import bank_minimum


def price(distance):
    return bank_minimum(15, distance/2, (1-distance)/2)/30


def rate_interval(distance):
    # (1-H_2(d))*ln 2 has only even nonnegative powers of 1-2d.
    z = 1-2*distance
    terms = 12
    assert 0 <= z < 1
    partial = sum(z**(2*j)/(2*j*(2*j-1)) for j in range(1, terms+1))
    upper = partial + z**(2*terms+2)/((2*terms+2)*(2*terms+1)*(1-z*z))
    ln2 = 2*sum(F(1, (2*j+1)*3**(2*j+1)) for j in range(28))
    remainder = F(2, 57*3**57)*F(9, 8)
    return partial/(ln2+remainder), upper/ln2


def critical_rate():
    lo, hi = F(0), F(1, 2)
    for _ in range(40):
        mid = (lo+hi)/2
        if price(mid) < F(3, 32):
            lo = mid
        else:
            hi = mid
    lower = rate_interval(hi)[0]
    upper = rate_interval(lo)[1]
    assert F(71516660, 10**11) < lower < upper < F(71516663, 10**11)
    eps = F(1, 32768)
    bad_radius = F(973, 2000)
    good_radius = F(241, 500)
    assert rate_interval(bad_radius)[0] > F(1, 2048)
    assert price(bad_radius*(1-F(1, 2500)))-eps > F(3, 32)
    assert rate_interval(good_radius)[1] < F(1, 1024)
    assert price(good_radius)+eps < F(3, 32)
    print(f"critical tested-shore distance [{float(lo):.12f},{float(hi):.12f}], "
          f"rate [{float(lower):.12f},{float(upper):.12f}]; finite-degree bounds 1/2048 and 1/1024")


def posterior_counts():
    total = 0
    # Each root site has its own descendant pivot and a further tested site.
    for q in (2, 3, 4):
        branches = [(i, q+i) for i in range(q)] + [(q+i, 2*q+i) for i in range(q)]
        for extra in ([], [(0, q+1)]):
            edges = branches+extra
            atoms = defaultdict(Counter)
            for x in range(1 << (3*q)):
                root = x % (1 << q)
                syn = tuple(((x >> u) ^ (x >> v)) & 1 for u, v in edges)
                atoms[syn][root] += 1
                total += 1
            assert {len(counts) for counts in atoms.values()} == {1 << (q-bool(extra))}
            assert all(len(set(counts.values())) == 1 for counts in atoms.values())
            if not extra:
                for answers, counts in atoms.items():
                    center = sum(answers[i] << i for i in range(q))
                    hist = Counter((x ^ center).bit_count() for x in counts)
                    assert [hist[i] for i in range(q+1)] == [comb(q, i) for i in range(q+1)]
    print(f"{total:,} rooted assignments with all local answers and one returning contact")


def literal_prices():
    checked = 0
    population = (0, 0, 1, 2)
    for tested in product((0, 1), repeat=3):
        m = F(sum(tested[j] for j in population), len(population))
        for h in (0, 1):
            hist = Counter()
            distinct = Counter()
            for addresses in product(range(len(population)), repeat=4):
                for coins in product((0, 1), repeat=4):
                    counts = [0, 0]
                    for i, (j, coin) in enumerate(zip(addresses, coins)):
                        sign = int(i >= 2)
                        if tested[population[j]] == (1 ^ h ^ sign) and coin == 0:
                            counts[sign] += 1
                    score = min(counts)
                    hist[score] += 1
                    if len(set(addresses)) == 4:
                        distinct[score] += 1
                    checked += 1
            expectation = sum(k*v for k, v in hist.items())/F(sum(hist.values()))
            finite = sum(k*v for k, v in distinct.items())/F(sum(distinct.values()))
            assert expectation == bank_minimum(2, m/2, (1-m)/2)
            collision = 1-F(24, 4**4)
            assert abs(expectation-finite) <= 2*collision
    print(f"{checked:,} literal star scores, with independent and without-replacement contacts")


def short_edges(graph, endpoints, labels, limit):
    """Mark a labeled edge if its deletion leaves a return of length below limit-1."""
    marked = set()
    for j, (p, c) in enumerate(zip(endpoints, labels)):
        graph.remove_edge(p, c, key=j)
        paths = nx.single_source_shortest_path_length(graph, p, cutoff=limit-2)
        if c in paths:
            marked.add(j)
        graph.add_edge(p, c, key=j)
    return marked


def switch_controls():
    rng = Random(933015)
    switches = merges = checks = 0
    for trial in range(12):
        # Degree two at each pivot and tested site; two tested sites per component.
        n = 48
        pivots = [i for i in range(2*n) for _ in range(2)]
        targets = [i for i in range(2*n) for _ in range(2)]
        rng.shuffle(targets)
        components = [-(v//2+1) for v in targets]
        graph = nx.MultiGraph()
        for j, (p, c) in enumerate(zip(pivots, components)):
            graph.add_edge(p, c, key=j)
        limit = 4 if trial % 2 == 0 else 6
        bad = short_edges(graph, pivots, components, limit)
        while True:
            projected = nx.MultiGraph()
            projected.add_edges_from((p, ~v) for p, v in zip(pivots, targets))
            parts = sorted(nx.connected_components(projected), key=len)
            if not bad and len(parts) == 1:
                break
            if bad:
                first = min(bad)
            else:
                first = next(j for j, p in enumerate(pivots) if p in parts[0])
            p, c = pivots[first], components[first]
            ball = set(nx.single_source_shortest_path_length(graph, p, cutoff=limit))
            ball.update(nx.single_source_shortest_path_length(graph, c, cutoff=limit))
            second = next(j for j, (v, z) in enumerate(zip(pivots, components)) if
                          j not in bad and v not in ball and z not in ball and
                          (bad or v not in parts[0]))
            v, z = pivots[second], components[second]
            graph.remove_edge(p, c, key=first)
            graph.remove_edge(v, z, key=second)
            graph.add_edge(p, z, key=first)
            graph.add_edge(v, c, key=second)
            targets[first], targets[second] = targets[second], targets[first]
            components[first], components[second] = z, c
            updated = short_edges(graph, pivots, components, limit)
            assert updated <= bad - {first}
            if bad:
                switches += 1
            else:
                after = nx.Graph((a, ~b) for a, b in zip(pivots, targets))
                assert nx.number_connected_components(after) == len(parts)-1
                merges += 1
            checks += len(pivots)
            bad = updated
        assert nx.is_connected(graph) and set(dict(graph.degree).values()) == {2, 4}
    print(f"{switches} short-cycle switches, {merges} projection merges and {checks:,} labeled returns")


if __name__ == "__main__":
    critical_rate()
    posterior_counts()
    literal_prices()
    switch_controls()
