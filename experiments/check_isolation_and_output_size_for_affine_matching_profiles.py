"""Check exact profile witnesses, tied determinant weights and a connected exponential table."""

from functools import partial
from itertools import permutations, product
from random import Random

from affine_component_profiles_for_three_shore_sat_matchings import color_profile, component_edges, component_matching
from check_affine_component_profiles_on_signed_sat_matchings import linked_cells
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from isolating_actual_lifts_of_matching_component_profiles import acquire_by_isolation, isolated_lifts
from rainbow_matchings_in_the_compact_sat_source import printed_rows
from three_shore_sat_matching_by_independent_color_parities import compact_matching_word, parity_basis


def prism(k):
    q = 2*k
    triples = [[i,(i+j)%q,i] for i in range(q) for j in (-1,0,1)]
    for i in range(0,q,2):
        a, b = 3*i+1, 3*(i+1)+2
        triples[a][2], triples[b][2] = triples[b][2], triples[a][2]
    return q, tuple(map(tuple,triples))


def tiled_profiles(k):
    q, triples = prism(k)
    masks = set()
    for choices in product((0,1), repeat=k):
        matching = set()
        for pair, rung in enumerate(choices):
            start = 6*pair
            matching.update((start+1,start+4) if rung else (start+2,start+3))
        assert all(len({triples[e][s] for e in matching}) == q for s in (0,1))
        masks.add(color_profile(triples, matching, 2))
    return masks


def controls():
    rng = Random(563521)
    count = 0
    for k in (2,3,4,8,12):
        q, triples = prism(k)
        edges = set(range(len(triples)))
        assert len(component_edges(triples, edges, 0, 1)) == 1
        basis = parity_basis(triples, edges, 0, 1)[0]
        masks = tiled_profiles(k)
        assert len(masks) == 1 << len(basis) == 1 << k
        count += len(masks)
        if k <= 4:
            table, _ = acquire_by_isolation(triples, edges, 0, 1, basis, rng=rng)
            assert table.keys() == masks
            for key, word in table.items():
                assert len(word) == q and color_profile(triples, word, 2) == key
    # Parallel options have distinct monomials and can use distinct characters.
    for colors in product(range(3), repeat=3):
        triples = [(0,0,c) for c in colors]
        edges = set(range(3))
        basis = parity_basis(triples, edges, 0, 1)[0]
        table, _ = acquire_by_isolation(triples, edges, 0, 1, basis, rng=rng)
        assert table.keys() == {1 << c for c in colors}
        assert all(len(word) == 1 for word in table.values())
    edges = set(range(9))
    for i in range(120):
        colors = list(range(3))*3
        rng.shuffle(colors)
        triples = [(e//3,e%3,c) for e,c in enumerate(colors)]
        expected = {color_profile(triples, [3*a+b for a,b in enumerate(p)], 2)
                    for p in permutations(range(3))}
        basis = parity_basis(triples, edges, 0, 1)[0]
        partial_table = isolated_lifts(triples, edges, 0, 1, basis, dict.fromkeys(edges,1))
        assert partial_table.keys() <= expected
        table, _ = acquire_by_isolation(triples, edges, 0, 1, basis, rng=rng)
        assert table.keys() == expected
    triples = [(i,j,i) for i,j in product(range(3), repeat=2)]
    assert isolated_lifts(triples, edges, 0, 1, [], dict.fromkeys(edges,1)) == {}
    class TiedWeights:
        def randint(self, low, high):
            return low
    table, work = acquire_by_isolation(triples, edges, 0, 1, [], rng=TiedWeights())
    assert table.keys() == {7} and work == 3
    print("tiled lifts, parallel inputs, signed color tables and tied fallback", count, 27, 120, work)
    q, triples = linked_cells(4)
    rows, _ = transformed(printed_rows(q,[(y,z,x) for x,y,z in triples]), rng)
    fast = partial(component_matching, acquire=partial(acquire_by_isolation, rng=rng))
    decision, word = compact_matching_word(rows, solver=fast)
    assert decision.rank == 2 and literal_score(rows, word) == 0
    for decorated in (False, True):
        scored = complete_native(rows, word, decorated)
        assert scored[2] == 0
        print("isolated named SAT word", decorated, scored)


if __name__ == "__main__":
    controls()
