"""Compare true injective endpoint pairs and count the five-clause parity obstructions."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import transversal_triples
from check_charged_quartet_cuts_on_expanding_sat_sources import exact_walk, incident
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from connected_five_clause_folded_sat_fixture import numbered_rows
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import bank_counts, complete_literal_word, quartet_loss
from shared_right_masks_on_the_degree_five_sat_expander import shared_mask_inventory


def injected_piece_tests():
    rows = transversal_triples()
    m = len(rows)
    incident_to = incident(rows)
    kernel = exact_walk(rows)
    measures = fixed_pairs = strict = 0
    for J, width in product((2, 3, 7, 60), (1, 2, 4, 6)):
        # Uniform binary right masks. Piece membership changes with chart, mask and exact index.
        membership = [[Counter((c//width, (c+j*j+t*(1+j)) % 3) for t in range(2))
                       for c in range(m)] for j in range(J)]
        pieces = set(key for record in membership for question in record for key in question)
        totals = [[0]*J for _ in range(J)]
        for piece in pieces:
            factors = [[sum(record[c][piece] for c in neighbors) for neighbors in incident_to.values()]
                       for record in membership]
            dots = [[sum(x*y for x,y in zip(first, second)) for second in factors] for first in factors]
            diagonal = sum(dots[j][j] for j in range(J))
            all_dots = sum(map(sum, dots))
            excluded = F(all_dots-diagonal, J*(J-1))
            iid = F(all_dots, J*J)
            variance = sum(sum((J*factor[k]-sum(v[k] for v in factors))**2 for k in range(len(factor)))
                           for factor in factors)
            assert iid-excluded == F(variance, J**3*(J-1)) >= 0
            strict += excluded < iid
            for j, row in enumerate(dots):
                for k, value in enumerate(row):
                    totals[j][k] += value
            # Recompute a designated asymmetric pair by literal same-variable transitions.
            direct = sum(weights*membership[0][c][piece]*membership[-1][d][piece]
                         for c, row in enumerate(kernel) for d, weights in row.items())
            assert direct == dots[0][-1]
            measures += 1
        cap = F(1, 3)+F(2*width, 3*m)
        for j, k in product(range(J), repeat=2):
            assert F(totals[j][k], 4*15*m) <= cap
            fixed_pairs += j != k
    # A nonpositive two-state swap reverses the per-piece variance inequality.
    functions = ((1, 0), (0, 1))
    def same(i, j):
        return F(sum(functions[i][c]*functions[j][1-c] for c in (0, 1)), 2)
    assert (same(0, 1)+same(1, 0))/2 == F(1, 2)
    assert sum(same(i,j) for i,j in product(range(2), repeat=2))/4 == F(1,4)
    return measures, fixed_pairs, strict


def shared_mask_tests(small):
    rows = transversal_triples()
    incidence = incident(rows)
    cliques = [incidence[min(incidence)]] if small else list(incidence.values())
    links = sorted(edge for clique in cliques for edge in combinations(sorted(clique), 2))
    colors = [(i+2*j) % 5 for i in range(5) for j in range(5)]
    inventory, honest, number = shared_mask_inventory(one_clique=small)
    assert len(links) == number and all(len({colors[c] for c in q}) == 5 for q in cliques)
    names = {}
    for pos, link in enumerate(links):
        frame = inventory[2*pos][0]
        for k, c in enumerate(link):
            signed = frame[30*k:30*k+30]
            signature = tuple((abs(a), abs(b), (a < 0) ^ (b < 0)) for a,b in zip(signed[::2], signed[1::2]))
            assert names.setdefault(c, signature) == signature
    primary = numbered_rows(inventory[:2*number], 2)
    raw = numbered_rows(inventory, 2)
    stars = {abs(raw[i][0]): raw[i:i+30] for i in range(0, len(raw), 30)}
    coords = {v: (v,0) for v in honest}
    primary_list = bank_counts({abs(primary[i][0]): primary[i:i+30]
                                for i in range(0, len(primary), 30)}, coords, True)
    total = 225*len(primary)//30
    best = total
    for mask in range(32):
        trial = {}
        for c, pairs in names.items():
            status = mask >> colors[c] & 1
            for a,b,phase in pairs:
                trial[a] = 0
                trial[b] = status ^ phase
        score = quartet_loss(primary_list, trial)
        same = sum((mask >> colors[a] ^ mask >> colors[b]) & 1 == 0 for a,b in links)
        assert score == 4*225*same
        best = min(best, score)
    assert 5*best == 2*total and quartet_loss(primary_list, honest) == total
    full = bank_counts(stars, coords, True)
    assert F(best, 225*len(stars)) > F(137, 440)
    edges = [(a, b) for _, a, b in raw]
    assert parity_error(edges, forest_word(edges)) > 0
    # The two extra frames share a quartet with opposite required parities.
    last = list(stars.values())[-8:]
    pinned = []
    for star in (last[0], last[4]):
        endpoints = (*star[0][1:], *star[15][1:])
        pinned.append((tuple(sorted(map(abs, endpoints))), 1 ^ (sum(v < 0 for v in endpoints) % 2)))
    assert pinned[0][0] == pinned[1][0] and pinned[0][1] != pinned[1][1]
    default = literal_score(raw, optimal_word(raw, dict.fromkeys(honest, 0)))
    assert 32*default >= 3*len(raw)
    lengths = []
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [tuple(reversed(row)) for block in blocks for row in block]
        Random(1759).shuffle(printed)
        if small:
            parsed, mode = record_from_native(printed)
            assert parsed.rows == tuple(raw) and mode == decorated
        ids = {abs(lit): abs(lit) for row in printed for lit in row}
        word, cost = complete_literal_word(printed, raw, decorated, ids, stars, honest)
        assert cost == literal_score(printed, word) == 0
        lengths.append(len(printed))
    return number, len(honest), len(stars), (best, total, 225*len(stars)), quartet_loss(full, honest), default, lengths


if __name__ == "__main__":
    print("index-dependent pieces, prescribed distinct index pairs, strict PSD comparisons", injected_piece_tests())
    for one in (True, False):
        print("shared chart links, sites, pivots, minimum primary/full counts and literal costs", shared_mask_tests(one))
