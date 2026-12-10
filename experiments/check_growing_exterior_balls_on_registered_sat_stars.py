"""Price finite-radius exterior rules, their actual seed overlaps and named SAT words."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import networkx as nx
import numpy as np

from check_fair_pair_packing_on_the_registered_sat_socket_geometry import cost
from check_fair_radius_one_rules_on_registered_sat_stars import (
    direct_moment, scaled_socket, table_value, walsh,
)
from check_gaussian_witnesses_on_signed_ordinary_triples import sqrt_bounds
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    DEGREE, PRE_JOIN_FRACTION, REPAIR, balanced_fallback, conditioned_rate, log_bounds,
)
from one_shore_majorities_on_numbered_sat_stars import priced_banks
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from planar_frustration_on_recovered_sat_pairs import PairSurface
from regular_socket_lifts_of_balanced_pivot_rows import parameters_at_rate


def geometry(rows, radius):
    graph = nx.Graph()
    stars = defaultdict(list)
    for p, a, b in rows:
        u, v = abs(a), abs(b)
        if u == v or graph.has_edge(u, v):
            raise ValueError("the exterior pair graph must be simple")
        graph.add_edge(u, v)
        stars[abs(p)].append((p, a, b))
    distance = {v: dict(nx.single_source_shortest_path_length(graph, v, cutoff=radius))
                for v in graph}
    trees = all(nx.is_tree(graph.subgraph(ball.keys())) for ball in distance.values())
    collisions = 0
    reads = Counter()
    for star in stars.values():
        seen = set()
        for _, a, b in star:
            cone = distance[abs(a)].keys() | distance[abs(b)].keys()
            collisions += bool(seen & cone)
            seen.update(cone)
        reads.update(seen)
    return graph, stars, distance, trees, collisions, max(reads.values())


def bank_constants():
    target = F(45, 16)
    masses = [F(comb(14, j) * 3**(14-j), 4**14) for j in range(15)]
    gamma = F(1, 2) - sum(x*x for x in masses) / 4
    assert gamma == 4*(cost(15, 15) - cost(14, 15))
    mu = cost(15, 15)
    root = sqrt_bounds(DEGREE)[0]
    elementary = mu - 15*gamma/root - F(435, 4*DEGREE)
    ln2 = log_bounds(F(2))[1]
    root_ln2 = sqrt_bounds(ln2.numerator*ln2.denominator)[1] / ln2.denominator
    entropy = mu - 15*gamma*root_ln2/root - F(435, 4*DEGREE)*ln2
    rms = F(1, 700)
    biased = mu - F(30, 4)*gamma*(rms*rms + 2/root)
    biased -= F(30*29, 32)*(3*rms + 2/root)**2
    assert elementary > F(2813465739, 10**9)
    assert entropy > F(2814081918, 10**9) and biased > target
    lengths = []
    rate = conditioned_rate(DEGREE, PRE_JOIN_FRACTION)[0]
    for exponent in (1, 30, 300, 800, 1600):
        base = 1 << exponent
        copies, g, _ = parameters_at_rate(base, DEGREE, REPAIR, rate, True, 60*base)
        radius = (g-2)//4
        assert 4*radius+2 <= g
        assert g == 8 or DEGREE**(32*radius) <= copies
        lengths.append((exponent, g, radius))
    print("Registered elementary, entropy and RMS-bias floors", float(elementary),
          float(entropy), float(biased), "strict cutoff", float(target), "sizing", lengths)
    return gamma


def check_curvature(gamma):
    differences = 0
    for left, right in product(range(16), repeat=2):
        for i, j in ((0, 0), (0, 1), (1, 1)):
            shifts = [(int(t == 0), int(t == 1)) for t in (i, j)]
            (a, b), (c, d) = shifts
            if left+a+c > 15 or right+b+d > 15:
                continue
            mixed = (min(left+a+c, right+b+d) - min(left+a, right+b)
                     - min(left+c, right+d) + min(left, right))
            assert abs(mixed) <= 1
            differences += 1
    rng = Random(21583)
    tested = 0
    for _ in range(160):
        rates = [F(rng.randrange(9), 8) for _ in range(30)]
        steps = [q - F(1, 4) for q in rates]
        observed = priced_banks((rates[:15], rates[15:]))
        intercept = cost(15, 15) + gamma*sum(steps)
        assert abs(observed-intercept) <= F(29, 2)*sum(x*x for x in steps)
        tested += 1
    print("Bank corner differences and inhomogeneous probability vectors", differences, tested)


def root_budget(graph, laws, distances, direct=False):
    spectra = {v: walsh(law) for v, law in laws.items()}
    incoming = Counter()
    edges = {}
    for u, v in graph.edges:
        by_child = {u: F(0), v: F(0)}
        covariance = F(0)
        for support, left in spectra[u].items():
            if not support or support not in spectra[v]:
                continue
            root = min(support)
            du, dv = distances[root][u], distances[root][v]
            assert abs(du-dv) == 1
            term = left*spectra[v][support]
            covariance += term
            by_child[u if du > dv else v] += abs(term)
        for child, part in by_child.items():
            incoming[child] += part*part
        if direct:
            assert covariance == direct_moment(laws[u], laws[v])
        edges[min(u, v), max(u, v)] = covariance
    assert all(x <= 1 for x in incoming.values())
    assert sum(x*x for x in edges.values()) <= 2*sum(incoming.values()) <= 2*len(graph)
    return edges


def local_laws(distance, radius, seed):
    rng = Random(seed)
    laws = {}
    for v, ball in sorted(distance.items()):
        far = sorted(k for k in ball if ball[k] == radius)
        rng.shuffle(far)
        other = sorted(k for k in ball if k != v and k not in far)
        rng.shuffle(other)
        order = (v, *far[:2], *other[:2])
        values = [-1, 1] * (1 << (len(order)-1))
        rng.shuffle(values)
        laws[v] = order, tuple(values)
    return laws


def finite_geometry():
    count = 0
    for graph in (nx.cycle_graph(11), nx.petersen_graph(), nx.balanced_tree(3, 3)):
        radius = 1 if graph.number_of_nodes() == 10 else 3
        distance = {v: dict(nx.single_source_shortest_path_length(graph, v, cutoff=radius))
                    for v in graph}
        assert all(nx.is_tree(graph.subgraph(d.keys())) for d in distance.values())
        for seed in range(6):
            root_budget(graph, local_laws(distance, radius, seed), distance, direct=True)
            count += graph.number_of_edges()
    # Endpoints 1 and 5 lie in different rows of star 101. Four other pivots
    # connect them by the four-edge exterior path. Their common radius-two seed is 3.
    rows = [(101, 1, 6), (-101, 5, 7), *((102+j, j+1, j+2) for j in range(4))]
    fresh = 200
    for p in range(101, 106):
        for sign in (1, -1):
            missing = 15 - sum(row[0] == sign*p for row in rows)
            for _ in range(missing):
                rows.append((sign*p, fresh, fresh+1))
                fresh += 2
    h = nx.Graph((('p', abs(p)), abs(v)) for p, a, b in rows for v in (a, b))
    assert nx.girth(h) == 10
    assert geometry(rows, 1)[4] == 0
    assert geometry(rows, 2)[4] == 1
    outcomes = [(z == x == 0, z == y == 0) for z, x, y in product((0,1), repeat=3)]
    assert sum(left and right for left, right in outcomes) == 1
    assert sum(left for left, right in outcomes) == sum(right for left, right in outcomes) == 2
    # Conversely, a single seed broadcast across K6 has squared edge sum 15 > 2N.
    assert nx.complete_graph(6).number_of_edges() > 2*6
    print("Direct nonlinear edge moments", count, "girth-ten hostile shared-row joint", F(1,8))


def incumbent_word(rows):
    """Run the earlier signed planar pair solver on all received opposite-literal demands."""
    counts = defaultdict(lambda: [0, 0])
    for _, a, b in rows:
        edge = tuple(sorted((abs(a), abs(b))))
        counts[edge][int((a < 0) == (b < 0))] += 1
    bits, price = PairSurface(counts).minimum(counts)
    assert price == 0
    return bits


def literal_scores(wire, bits):
    results = []
    for flip in (0, 1):
        word, cost_estimate = wire.word(bits, flip)
        # An independent dense lookup reads the truth value of every signed literal.
        table = np.zeros(wire.anchor + word.private_bits.size + 1, dtype=np.uint8)
        table[word.source_names] = word.source_bits
        table[wire.anchor+1:] = word.private_bits.ravel()
        truth = table[np.abs(wire.rows)] == (wire.rows > 0)
        score = int(np.count_nonzero(~np.any(truth, axis=1)))
        assert score == cost_estimate
        results.append(score)
    return tuple(results)


def native_files(folder):
    for label, rows in (('socket', scaled_socket()), ('fallback', tuple(balanced_fallback(30)))):
        previous = None
        for decorated in (False, True):
            path = folder/f'{label}-{int(decorated)}.rows'
            digest = write_native(path, rows, decorated)
            wire = PackedNative(path)
            graph, stars, dist, trees, overlaps, read = geometry(wire.raw.rows, 4)
            if label == 'socket':
                assert trees and overlaps == 0 and set(dict(graph.degree()).values()) == {2}
                assert {len(c) for c in nx.connected_components(graph)} == {120}
                laws = local_laws(dist, 4, 25231)
                rho = root_budget(graph, laws, dist)
                mean = F(0)
                for star in stars.values():
                    banks = [[], []]
                    for p, a, b in star:
                        u, v = sorted((abs(a), abs(b)))
                        sign = -1 if (a < 0) != (b < 0) else 1
                        banks[p < 0].append((1+sign*rho[u, v])/4)
                    mean += priced_banks(banks)
                rng = Random(859)
                words = []
                for _ in range(4):
                    tape = {v: rng.randrange(2) for v in sorted(graph)}
                    words.append({v: int(table_value(law, tape) > 0) for v, law in laws.items()})
                scores = [literal_scores(wire, bits) for bits in words]
                incumbent = literal_scores(wire, incumbent_word(wire.raw.rows))
                assert incumbent == (0, 0)
            else:
                assert not trees and overlaps > 0
                shores = nx.bipartite.color(graph)
                scores = [literal_scores(wire, {v: (a,b)[shores[v]] for v in graph})
                          for a, b in product((0,1), repeat=2)]
                assert scores == [(0,0)]*4
                mean, incumbent = F(0), scores[0]
            record = (mean, scores, incumbent)
            assert previous is None or previous == record
            previous = record
            print(path.name, len(wire.rows), digest, "read", read, "mean", float(mean),
                  "two words", scores, "structural word and complement", incumbent, flush=True)


if __name__ == '__main__':
    check_curvature(bank_constants())
    finite_geometry()
    with TemporaryDirectory() as folder:
        native_files(Path(folder))
