"""Sixty-site stars with no common exterior pair, balanced signs and full numbered words."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from random import Random

import networkx as nx

from affine_heat_bath_on_received_signed_marks import PENALTY, native_heat_bath_word
from check_retained_four_uniform_phase_rigidity import linear_cells
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from css_regular_recognition import linear_solve
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, rename_marks, row_marks


def paired_transits(stars, selected):
    endpoints = defaultdict(list)
    for pivot, slots in stars.items():
        for v in slots:
            if v in selected:
                endpoints[v].append(pivot)
    graph = nx.Graph()
    for v, (p, q) in endpoints.items():
        graph.add_edge(p, q, name=v)
    result = defaultdict(list)
    for comp in nx.connected_components(graph):
        tour = list(nx.eulerian_circuit(graph.subgraph(comp), source=min(comp)))
        for i, (b, c) in enumerate(tour):
            a, endpoint = tour[i-1]
            assert endpoint == b
            result[b].append((graph[a][b]["name"], graph[b][c]["name"]))
    return result


def balanced_endpoint_bits(edges):
    """Assign exactly half negative at each vertex, respecting every specified pair parity."""
    graph = nx.MultiGraph()
    for j, (u, v, opposite) in enumerate(edges):
        graph.add_edge(u, v, key=j, opposite=opposite)
    bits = [None]*len(edges)
    for component in nx.connected_components(graph):
        tour = nx.eulerian_circuit(graph.subgraph(component), source=min(component), keys=True)
        start = 0
        for u, v, j in tour:
            left, right, opposite = edges[j]
            stop = start ^ opposite
            bits[j] = (start, stop) if u == left else (stop, start)
            start = 1 ^ stop
        if start != 0:
            raise ValueError("an outer component has an odd number of same-sign edge requirements")
    balance = Counter()
    for (u, v, opposite), (s, t) in zip(edges, bits):
        assert s^t == opposite
        balance[u] += 1-2*s
        balance[v] += 1-2*t
    assert set(balance.values()) == {0}
    return bits


def signed_linear_print(join_active):
    stars, active = linear_cells()
    p, q = (0, 0), (1, 0)
    u = next(v for v in stars[p] if (v in active) == join_active)
    v = next(v for v in stars[q] if (v in active) == join_active)
    stars[p][stars[p].index(u)] = v
    stars[q][stars[q].index(v)] = u
    sites = {v for slots in stars.values() for v in slots}
    measured = paired_transits(stars, active)
    other = paired_transits(stars, sites-active)
    edges = []
    addresses = []
    tags = {}
    for j, pivot in enumerate(sorted(stars)):
        name = max(sites)+j+1
        tag_pos, tag_neg = measured[pivot]
        pos = [tag_pos, *other[pivot][:14]]
        neg = [tag_neg, *other[pivot][14:]]
        tags[name] = (tuple(sorted(tag_pos)), tuple(sorted(tag_neg)))
        for sign, bank, slot in ((0, pos, j%225//15), (1, neg, j%15)):
            bank[0], bank[slot] = bank[slot], bank[0]
            for i, (u, v) in enumerate(bank):
                # One tagged exception per cell. Each passive cell has two untagged exceptions.
                damaged = sign and ((pivot[1] == 0 and i == slot) or
                                    (pivot[1] in (1, 2) and i == (slot+1)%15))
                parity = 1^sign^int(damaged)
                edges.append((u, v, parity))
                addresses.append((name, sign))
    signs = balanced_endpoint_bits(edges)
    rows = [(name if not s else -name, u if not a else -u, v if not b else -v)
            for (name, s), (u, v, _), (a, b) in zip(addresses, edges, signs)]
    assert row_marks(rows, compiled=True, designation=set(tags)) == tags
    checks = MarkedComparisons(rows, tags, set(tags))
    plant = dict.fromkeys(sites | set(tags), 0)
    assert literal_score(rows, plant) == 0 and sum(checks.profile(plant).values()) == 2
    negs = Counter(v for _, a, b in rows for v in (a, b))
    assert all(negs[v] == negs[-v] == 1 for v in sites)
    assert (linear_solve(checks.ordered) is not None) == join_active
    return tuple(rows), tags


def native_margins():
    mu = F(405989817103029675, 144115188075855872)
    b = F(1564232384641751, 144115188075855872)
    delta, gamma = F(1, 2**18), F(1, 4096)
    # Four cross opportunities per clean cell, an asymptotically small exceptional allowance,
    # and a linear number of genuinely noisy cells.
    spoiled = 4*(1-PENALTY) + F(1, 10**5) + F(1, 2**51)
    mean = mu-b/2 + gamma/2 + 4*delta + 2*spoiled + F(1, 100000)
    marked = F(501, 2000)+4*delta+spoiled+F(1, 100000)
    assert F(45, 16)-mean > F(3, 10000) and marked < F(251, 1000)
    return float(F(45, 16)-mean), float(marked)


def physical_runs():
    runs = []
    for join_active in (False, True):
        rows, tags = signed_linear_print(join_active)
        for decorated in (False, True):
            rng = Random(6528+2*join_active+decorated)
            _, _, blocks = print_native(rows, decorated)
            printed, names = transformed([clause for block in blocks for clause in block], rng)
            labels = rename_marks(tags, names)
            examples = []
            for penalty in (PENALTY, F(1, 4)):
                for _ in range(3):
                    word, loss, failures, (ranks,) = native_heat_bath_word(printed, labels, 1, rng, penalty)
                    assert literal_score(printed, word) == loss and set(word) == set(map(abs, names.values()))
                    examples.append((failures, loss, ranks, 32*loss < 3*len(rows)))
            runs.append((join_active, len(printed), examples))
    return runs


if __name__ == "__main__":
    print("Native gap and marked mean before concentration", native_margins(), flush=True)
    print("Linear regular printed raw words", physical_runs())
