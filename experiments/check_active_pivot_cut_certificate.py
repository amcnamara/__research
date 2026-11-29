"""Literal cut, cycle-distance and native checks for prescribed pivot orientations."""

from itertools import combinations, product
from random import Random

from active_pivot_cut_certificate import complete, component_cut, shortest_unbalanced, signed_components
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def literal_minimum(edges):
    n = 1 + max(max(u, v) for u, v, _ in edges)
    return min(sum(x[u] ^ x[v] ^ label for u, v, label in edges)
               for x in product((0, 1), repeat=n))


def run_component_tests():
    clique = list(combinations(range(4), 2))
    bipartite = [(u, v) for u in range(3) for v in range(3, 6)]
    counts = []
    for base in (clique, bipartite):
        controls = 0
        for labels in product((0, 1), repeat=len(base)):
            edges = [(u, v, bit) for (u, v), bit in zip(base, labels)]
            graph, = signed_components(edges)
            g = shortest_unbalanced(graph)
            optimum = literal_minimum(edges)
            assert (g is None) == (optimum == 0)
            assert g is None or optimum*g <= len(edges)
            # One representative per vertex-switching class suffices for the LP.
            forest = {(0, 1), (0, 2), (0, 3)} if base == clique else {
                (0, 3), (0, 4), (0, 5), (1, 3), (2, 3)}
            if all(not b for u, v, b in edges if (u, v) in forest):
                cut = component_cut(graph)
                assert cut is not None
                observed = sum(cut[u] ^ cut[v] ^ b for u, v, b in edges)
                assert observed == 0 if g is None else observed <= len(edges)//g
                controls += 1
        counts.append((2**len(base), controls))
    return counts


def make_stars(base, labels):
    """15 independent copies per polarity; the same pivot selects one edge across copies."""
    p = len(base)
    n = 1 + max(max(edge) for edge in base)
    rows = []
    for index, ((u, v), relation) in enumerate(zip(base, labels), 1):
        for bank, copy in product((0, 1), range(15)):
            offset = p + 1 + (bank*15 + copy)*n
            flip = (index + copy + bank) % 2
            a = -(offset+u) if flip else offset+u
            b = -(offset+v) if flip ^ 1 ^ relation else offset+v
            rows.append((-index if bank else index, a, b))
    return rows, dict.fromkeys(range(1, p+1), 0)


def native_controls(rows, orientation, rng):
    checked = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed, renaming = transformed([r for block in blocks for r in block], rng)
        received_pivots = {abs(renaming[p]): b ^ (renaming[p] < 0) for p, b in orientation.items()}
        source, kind, mapping = recover_printed_junctions(printed)
        recovered = {v: received_pivots[abs(image)] ^ (image < 0)
                     for v, image in mapping.items() if abs(image) in received_pivots}
        word, score, errors = complete(source, recovered)
        full = _physical_word(printed, source, kind, mapping, word, score)
        assert literal_score(printed, full) == score < 3*len(rows)/32
        assert all(full[p] == b for p, b in received_pivots.items())
        checked.append((len(printed), score, errors))
    return checked


if __name__ == "__main__":
    print("signings and exact LP switching classes", run_component_tests())
    rng = Random(808)
    k4 = list(combinations(range(4), 2))
    k33 = [(u, v) for u in range(3) for v in range(3, 6)]
    for base, labels in ((k4, [1]*6), (k33, [1, 0, 1, 0, 0, 1, 1, 1, 0])):
        rows, orientation = make_stars(base, labels)
        word, score, errors = complete(rows, orientation)
        assert literal_score(rows, word) == score and score*32 < 3*len(rows)
        print("native clauses, scored failures and opposition errors", native_controls(rows, orientation, rng))
    k5 = list(combinations(range(5), 2))
    edges = [(u, v, 1) for u, v in k5]
    graph, = signed_components(edges)
    assert literal_minimum(edges) == 4 and shortest_unbalanced(graph) == 3
    assert component_cut(graph) is None
    rows, orientation = make_stars(k5, [1]*10)
    assert complete(rows, orientation) is None
    # Removing one edge per copy makes each copy planar. Test the actual signed words.
    result = complete(rows, orientation, deleted=range(15))
    assert result is not None and result[2] == 60
    print("K5 control: active edges, minimum disagreement, integral pass budget", 150, 60, "strictly below 56.25")
