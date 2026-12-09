"""Compare real, binary, weighted and literal SAT witnesses on the same three-shore source."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random

import networkx as nx
import numpy as np
from scipy.optimize import linprog

from affine_component_profiles_for_three_shore_sat_matchings import color_profile, lift_affine_tables
from check_compact_sat_words_from_four_row_cores import received_trace
from check_every_named_edge_in_matching_profile_determinants import full_weight_join
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from compact_incidence_modes import rref
from pair_multiplicities_and_nearest_profiles_on_compact_sat_matchings import (
    compact_multiplicity_word, small_table,
)
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows, rainbow_word
from three_shore_exact_covers_from_equal_kernel_columns import compact_kernel_word, kernel_matching, kernel_signatures
from three_shore_sat_matching_by_independent_color_parities import ranked_matching


PERMUTATIONS = (
    (tuple(range(9)), tuple(range(9))),
    ((0,5,1,6,8,2,7,4,3), (7,8,4,1,0,2,6,3,5)),
    ((6,7,1,8,3,5,4,0,2), (2,7,6,4,5,1,0,3,8)),
)
CELL = tuple((i, a[i], b[i]) for a, b in PERMUTATIONS for i in range(9))
# X and Y may use different edge indices for the same logical option.
PORTS = ((1,3), (12,13), (18,24))


def projection_maxima(triples, a, b):
    """Enumerate endpoint permutations directly in the nine-site cell."""
    by_pair = defaultdict(list)
    for e, row in enumerate(triples):
        by_pair[row[a], row[b]].append(e)
    neighbors = defaultdict(list)
    for x, y in by_pair:
        neighbors[x].append(y)
    candidates = []
    def visit(x, used, pairs, weight):
        if x == len(neighbors):
            candidates.append((weight, tuple(pairs)))
            return
        for y in neighbors[x]:
            if y not in used:
                visit(x+1, used|{y}, pairs+[(x,y)], weight+len(by_pair[x,y]))
    visit(0, set(), [], 0)
    best = max(weight for weight, _ in candidates)
    return by_pair, best, [p for w, p in candidates if w == best]


def all_covers(triples):
    groups = defaultdict(list)
    for e, (x,y,z) in enumerate(triples):
        groups[x].append(e)
    covers = []
    for choice in product(*(groups[x] for x in sorted(groups))):
        if all(len({triples[e][i] for e in choice}) == len(groups) for i in (1,2)):
            covers.append(frozenset(choice))
    return covers


def incumbent_lp(rows, edge_count, objective=None):
    from scipy.sparse import csr_matrix
    eq = csr_matrix((np.ones(sum(map(len, rows))),
                     ([i for i, row in enumerate(rows) for _ in row], [e for row in rows for e in row])),
                    shape=(len(rows), edge_count))
    cost = np.zeros(edge_count) if objective is None else objective
    ans = linprog(cost, A_eq=eq, b_eq=np.ones(len(rows)), bounds=(0,1), method="highs")
    assert ans.success
    integral = np.max(np.abs(ans.x-np.rint(ans.x))) < 1e-8
    return {i for i, x in enumerate(ans.x) if x > 0.5} if integral else None


def seed_checks():
    q = 9
    covers = all_covers(CELL)
    assert set(covers) == {frozenset(range(9*j,9*j+9)) for j in range(3)}
    rows, signatures, dimension = kernel_signatures(CELL, q)
    dense = [[int(e in r) for e in range(27)] for r in rows]
    assert 27-len(rref(dense, 27)[1]) == dimension == 2
    assert len(set(signatures)) == 3
    immobile = set(e for pair in PORTS for e in pair)
    for (a,b), nmax in zip(combinations(range(3),2), (2,5,8), strict=True):
        by, peak, opts = projection_maxima(CELL,a,b)
        assert len(by) == 24 and peak == 12 and len(opts) == nmax
        assert all(sum(len(by[CELL[e][a],CELL[e][b]]) for e in c) == 11 for c in covers)
        assert all(len(by[CELL[e][a], CELL[e][b]]) == 1 for e in immobile)
        assert any(all((CELL[e][a], CELL[e][b]) not in opt for e in immobile) for opt in opts)
        graph = nx.Graph()
        graph.add_edges_from((v[a], ~v[b]) for e,v in enumerate(CELL) if e not in immobile)
        assert len(graph) == 18 and nx.is_connected(graph)
        table = small_table(CELL, set(range(27)), a, b)
        assert full_weight_join([table], q)[0] == "perfect"
    raw, _ = transformed(printed_rows(q,CELL), Random(101))
    model = RainbowSource(raw)
    decision, old = compact_kernel_word(raw)
    assert decision.status == "perfect" and literal_score(raw, old) == 0
    assert compact_multiplicity_word(raw)[1] is None and rainbow_word(model.triples,q) is None
    assert ranked_matching(q,model.triples).status == "perfect"
    real, _, _ = kernel_signatures(model.triples,q)
    lp = incumbent_lp(real,27)
    assert lp is not None and literal_score(raw, model.old_word(lp)) == 0
    flow = model.source.robust_word().word
    assert literal_score(raw,flow) == 16
    for decorated in (False, True):
        named = [complete_native(raw, w, decorated) for w in (old,model.old_word(lp),flow)]
        assert [n[2] for n in named] == [0,0,16]
        print("nine-site signed native", decorated, named)
    bad = [(x,y,z) for x,row in enumerate(((0,0,1),(2,2,0),(1,1,2))) for y,z in enumerate(row)]
    assert not all_covers(bad) and kernel_matching(3,bad).status == "infeasible"
    print("three covers, fifteen maximum pairings, 6 neutral ports, rational and binary ranks 25")


if __name__ == "__main__":
    seed_checks()
