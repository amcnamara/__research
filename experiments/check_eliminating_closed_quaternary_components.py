"""Compare modular elimination with accepted spanning-tree seeds on actual prints."""

from itertools import combinations, product
from random import Random
from unittest.mock import patch

from check_irregular_quaternary_quotients import cubic_expansion
from check_sampling_closed_quaternary_additions import make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from eliminating_closed_quaternary_components import QuotientElimination, _elimination_order
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw, DIGITS


def small_prints():
    rng = Random(91507)
    edges = list(combinations(range(4), 2))
    counts = zeros = ranks = 0
    for mask in range(64):
        crossed = {i for i in range(6) if mask >> i & 1}
        rows = make_rows(edges, crossed, rng, general=True)
        law = ClosedQuaternaryLaw(rows)
        words = []
        for seed in product(DIGITS, repeat=len(law.chords)):
            word = law.tree_trial(seed)
            if word is not None:
                words.append(word)
        for order in (None, reversed(range(len(law.roots)))):
            engine = QuotientElimination(law, order)
            for trial in range(9):
                pins = {e: rng.randrange(4) for e in law.free
                        if trial and rng.randrange(3) == 0}
                expected = [w for w in words if all(w[e] == d for e, d in pins.items())]
                assert engine.count(pins) == len(expected)
                counts += 1
                zeros += not expected
                if expected:
                    index = rng.randrange(len(expected))
                    word = engine.unrank(index, pins)
                    assert word in expected and not loss(literal_masks(rows), law.named_word(word))
                    ranks += 1
                else:
                    try:
                        engine.unrank(0, pins)
                    except IndexError:
                        pass
                    else:
                        raise AssertionError("empty restricted fiber accepted an index")
    return counts, zeros, ranks


def graph_widths():
    # A subdivided K4 has empty 3-core yet filling every subdivision restores K4.
    graphs = ([(i, (i+1) % 45) for i in range(45)],
              [(i, (i-1)//2) for i in range(1, 511)],
              [(u, 4+i) for i, pair in enumerate(combinations(range(4), 2)) for u in pair])
    widths = []
    for edges in graphs:
        n = 1 + max(max(pair) for pair in edges)
        neighbors = [set() for _ in range(n)]
        for u, v in edges:
            neighbors[u].add(v)
            neighbors[v].add(u)
        widths.append(_elimination_order(neighbors, None)[1])
    assert widths == [2, 1, 3]
    return widths


def native_cycle():
    k = 40
    edges, crossed = cubic_expansion([(u, (u+1) % k) for u in range(k)])
    rows = make_rows(edges, crossed, Random(389))
    law = ClosedQuaternaryLaw(rows)
    engine = law.component_elimination()
    assert len(law.roots) == k and engine.width == 2
    assert not law._error_at_most(1)
    with patch.object(law, "forest_count", side_effect=AssertionError("global residue table")):
        count = engine.count()
        assert law.count_interval(1) == (count, count)
        assert not loss(literal_masks(rows), law.draw(Random(211)))
        with patch("completing_balanced_physical_witnesses.balanced_full_sampler",
                   side_effect=lambda n, r, k, d, **kwargs: (n, r, k, d)):
            names, received, retained, draw = law.physical_sampler(2)
            assert (names, received, retained) == (law.names, rows, 2)
            assert not loss(literal_masks(rows), draw(Random(797)))
    assert law.suffix_counts is None
    return len(rows), k, count


if __name__ == "__main__":
    print("restricted counts, zero counts, unranked complete register words", small_prints())
    print("elimination widths of cycle, binary tree, subdivided clique", graph_widths())
    print("printed rows, quotient cycle size, exact digit count", native_cycle())
