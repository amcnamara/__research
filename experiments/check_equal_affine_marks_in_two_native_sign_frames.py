"""Price two literal half-edge sign frames with identical scheduled four-site marks."""

from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, row_marks
from one_signed_affine_sweep_on_switched_cliques import SwitchedCliques


def site(bag, lane):
    return 1 + 30*bag + lane


def cube_sources():
    graph = nx.Graph()
    for vertex in range(16):
        graph.add_edges_from((vertex, vertex ^ (1 << j)) for j in range(4))
    edges = list(nx.eulerian_circuit(graph, source=0))
    planted = {site(i, j): int(i in (0, 15) and j == 1) for i in range(16) for j in range(30)}
    sources = [[], []]
    rng = Random(180147)
    for i, (u, v) in enumerate(edges):
        pivot = 481 + i
        # Both frames have the same product on each edge. At the eight cut
        # edges of {0,15}, the rival assigns positive signs to both half-edges.
        euler = (int(u in (0, 15)), int(v in (0, 15)) ^ 1)
        rival = (0, 0) if euler[0] == euler[1] else euler
        first = rng.getrandbits(1)
        banks = [list(range(0, 30, 2)), list(range(1, 30, 2))]
        for bank, slot in zip(banks, divmod(i, 15)):
            bank[0], bank[slot] = bank[slot], bank[0]
        for j in banks[0] + banks[1]:
            a, b = site(u, j), site(v, j)
            if j == 0:
                signs = [(first, 1 ^ first)] * 2
            elif j == 1:
                signs = [(first ^ left, 1 ^ first ^ right) for left, right in (euler, rival)]
            else:
                left = rng.getrandbits(1)
                signs = [(left, left ^ 1 ^ (j % 2))] * 2
            for rows, (left, right) in zip(sources, signs):
                rows.append((-pivot if j % 2 else pivot, -a if left else a, -b if right else b))
    return sources, planted


def tail_table():
    """Count the four possible endpoint frames by summing the tails of the minimum."""
    masses = [1]
    for _ in range(14):
        masses = [
            (3*masses[i] if i < len(masses) else 0) + (masses[i-1] if i else 0)
            for i in range(len(masses) + 1)
        ]
    tails = [sum(masses[j:]) for j in range(16)]
    values = {}
    for left, right in product((0, 1), repeat=2):
        count = 0
        for x, y in product((0, 1), repeat=2):
            first = int(x == y == 0)
            second = int((x ^ left) == (y ^ right) == 0)
            count += sum(tails[level-first] * tails[level-second] for level in range(1, 16))
        values[left, right] = Fraction(count, 4 * 4**28)
    return values


def phase_mean(rows, phase, table):
    total = 0
    for i in range(32):
        j, k = divmod(i, 15)
        _, a, b = rows[30*i+j]
        _, c, d = rows[30*i+15+k]
        total += table[(a < 0) ^ (c < 0) ^ phase, (b < 0) ^ (d < 0) ^ phase]
    return total / 32


def check_frames():
    sources, planted = cube_sources()
    models = []
    for rows in sources:
        assert literal_score(rows, optimal_word(rows, planted)) == 0
        pivots = {abs(row[0]) for row in rows}
        marks = row_marks(rows, compiled=True, designation=pivots)
        models.append(MarkedComparisons(rows, marks, pivots))
    assert models[0].ordered == models[1].ordered
    assert len({a for a, _ in models[0].ordered}) == 32

    table = tail_table()
    balanced, rival = [[phase_mean(rows, z, table) for z in (0, 1)] for rows in sources]
    threshold = Fraction(45, 16)
    assert rival[1] < balanced[0] == balanced[1] < threshold < rival[0]
    assert sum(rival) == sum(balanced)
    print("Conditional mean loss per pivot in each phase", tuple(map(float, balanced)),
          tuple(map(float, rival)))

    rng = Random(120016)
    for _ in range(65):
        exterior = {site(i, j): rng.randrange(2) for i in range(16) for j in range(30)}
        for i in range(16):
            exterior[site(i, 1)] = exterior[site(i, 0)]
    words = [optimal_word(rows, exterior) for rows in sources]
    assert all(sum(model.profile(exterior).values()) == 8 for model in models)
    for rows, word, expected in zip(sources, words, (89, 90)):
        assert literal_score(rows, word) == expected
        for decorated in (False, True):
            _, _, blocks = print_native(rows, decorated)
            printed, names = transformed([row for block in blocks for row in block],
                                         Random(180115 + decorated))
            canonical = lift_named_word(rows, word, decorated)
            full = {abs(v): canonical[j] ^ (v < 0) for j, v in names.items()}
            assert literal_score(printed, full) == expected
            assert len(printed) == (24000 if decorated else 18240)
    print("Identical marked errors 8/32; native losses 89 and 90 at cutoff 90")


def check_original_degree():
    degree = 3571320
    skeleton = [(0, 1), (1, 2), (2, 3), (0, 3)]
    reversals = [((0, 12), (0, 13)), ((2, 14), (2, 15)), ((3, 18), (3, 19))]
    model = SwitchedCliques(degree + 1, skeleton, reversals)
    draw = model.fair_sweep(Random(180029))
    assert (draw.marks, draw.initial_errors, draw.final_errors, draw.fresh_rank) == (
        25508660227440, 12754329994393, 6377166453597, 7)
    assert 100 * draw.final_errors < 27 * draw.marks
    print("Full-degree exact count sweep", draw)


if __name__ == "__main__":
    check_frames()
    check_original_degree()
