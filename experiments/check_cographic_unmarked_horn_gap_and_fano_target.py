"""Check the tetrahedral reduction on all local words and on damaged, fully printed inputs."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_antipodal_region_gap_on_signed_ternary_requests import read_old
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from clause_transversals_from_signed_horn_region_queries import NominationRegions
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from excluded_normal_minors import dual_columns
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from many_retained_horn_heads_on_a_direct_signed_split import lift_split_work, rounded_split_work
from marked_cographic_syndromes_on_antipodal_horn_regions import marked_cographic_word, signed_odd_price
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests, selector_requests
from one_positive_seed_in_the_signed_sat_ring import split_work
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def tetrahedron(row, private):
    faces = [(a,b,e) for (a,b),e in zip(combinations(row, 2), private, strict=True)]
    return faces+[tuple(private)]


def tetra_extension(row, private, word):
    for (a,b),e in zip(combinations(row, 2), private, strict=True):
        word[e] = 1 ^ word[abs(a)] ^ (a < 0) ^ word[abs(b)] ^ (b < 0)


def request_losses(requests, word):
    return sum(sum(word[abs(v)] ^ (v < 0) for v in row) != 1 for row in requests)


def fano_prices():
    checked = 0
    for signs in product((1,-1), repeat=3):
        row = tuple(v*s for v,s in enumerate(signs, 1))
        private = (4,5,6)
        faces = tetrahedron(row, private)
        for x in product(range(2), repeat=6):
            word = dict(enumerate(x, 1))
            totals = [sum(word[abs(v)] ^ (v < 0) for v in c) for c in faces]
            ones = sum(word[abs(v)] ^ (v < 0) for v in row)
            assert sum(n != 1 for n in totals) >= (ones != 1)
            canonical = dict(word)
            tetra_extension(row, private, canonical)
            assert all(t % 2 for t in totals) == (canonical == word)
            assert request_losses(faces, canonical) == (1, 0, 1, 4)[ones]
            checked += 1
        model = signed_odd_price(faces, [1]*4)
        assert set(model.weights.values()) == {2}
        standard, rank = standard_columns(list(model.columns.values())+[model.syndrome])
        assert rank == 3 and set(standard) == set(range(1, 8))
        dual = dual_columns(list(model.columns.values()))
        assert graphic_edges(dual, max(dual).bit_length()) is not None
        assert marked_cographic_word(model) is None
    return checked


def cographic_gap_print(formula):
    selectors = selector_requests(formula)
    top = max(abs(v) for row in selectors for v in row)
    blocks = []
    faces = []
    for row in selectors:
        private = tuple(range(top+1, top+4))
        blocks.append((row, private))
        faces.extend(tetrahedron(row, private))
        top += 3
    for _ in range(len(formula)//5):
        anchors = tuple(range(top+1, top+4))
        private = tuple(range(top+4, top+7))
        blocks.append((anchors, private))
        faces.extend(tetrahedron(anchors, private))
        top += 6
    tables, occurrences = mandatory_requests(faces)
    return selectors, blocks, faces, tables, occurrences


def expanded_word(formula, bits, selectors, blocks, occurrences, system):
    chosen = dict(bits)
    for j, row in enumerate(formula):
        nominee = next((k for k,v in enumerate(row) if bits[abs(v)] ^ (v < 0)), 0)
        for k, z in enumerate(selectors[4*j]):
            chosen[z] = int(k == nominee)
            dummy = selectors[4*j+1+k][2]
            chosen[dummy] = (k != nominee) and bits[abs(row[k])] ^ (row[k] < 0)
    for j, (row, private) in enumerate(blocks):
        if j >= len(selectors):
            chosen.update(zip(row, (1,0,0)))
        tetra_extension(row, private, chosen)
    word = {abs(v): chosen[name] ^ (v < 0) for name,group in occurrences.items() for v in group}
    for ports, region in system.regions:
        word.update(region.solve({v: word[v] for v in ports}))
    return word


def oriented_charts():
    rng = Random(416988)
    formula = [literal_row((1,2,3), j) for j in (0,2,3,5,7)]
    selectors, blocks, faces, tables, names = cographic_gap_print(formula)
    work = table_rows(tables)
    assert len(work) == 246*len(formula)
    assert max(map(len, names.values())) == 10
    assert max(Counter(abs(v) for c in work for v in c).values()) == 12
    system = NominationRegions(signed_tables(work))
    price = signed_odd_price(faces, [1]*len(faces))
    names_order = sorted(names, key=lambda v: bool(price.weights[v]))
    free = [v for v in names_order if not price.weights[v]]
    standard, _ = standard_columns([price.columns[v] for v in names_order]+[price.syndrome])
    contracted = max(standard[:len(free)], default=0).bit_length()
    paid = [v >> contracted for v in standard[len(free):]]
    dual = dual_columns(paid[:-1])
    assert graphic_edges(dual, max(dual).bit_length()) is not None
    assert marked_cographic_word(price) is None
    # Contract all columns outside one independent four-face block. Its six paid
    # orientation columns and the residual signed target must be the Fano plane.
    single = set(blocks[-1][0]+blocks[-1][1])
    outside = [price.columns[v] for v in names_order if v not in single]
    reduced, _ = standard_columns(outside+[price.columns[v] for v in sorted(single)]+[price.syndrome])
    shift = max(reduced[:len(outside)]).bit_length()
    assert {v >> shift for v in reduced[len(outside):]} == set(range(1,8))

    split = split_work(work)
    raw = encode(split)
    trials = damaged = 0
    for x in product(range(2), repeat=3):
        bits = dict(enumerate(x, 1))
        word = expanded_word(formula, bits, selectors, blocks, names, system)
        d = loss(formula, bits)
        assert loss(work, word) == d
        for radius in (0, 1, 2, 9, 32, 151):
            for _ in range(3):
                perturbed = dict(word)
                for v in rng.sample(sorted(word), radius):
                    perturbed[v] ^= 1
                modes = read_old(names, perturbed)
                k = request_losses(faces, modes)
                assert loss(formula, modes) <= k <= 5*loss(work, perturbed)
                trials += 1
        printed = raw.extend(lift_split_work(work, word))
        assert loss(raw.rows, printed) == d
        for radius in (0, 1, 3, 73):
            perturbed = dict(printed)
            for v in rng.sample(sorted(printed), radius):
                perturbed[v] ^= 1
            y = raw.decode(perturbed)
            w = rounded_split_work(work, y)
            modes = read_old(names, w)
            assert loss(formula, modes) <= request_losses(faces, modes) <= 5*loss(work, w)
            assert loss(work, w) <= 6*loss(split, y) and loss(split, y) <= 2*loss(raw.rows, perturbed)
            damaged += 1
    return len(faces), len(free), len(work), len(raw.rows), trials, damaged


if __name__ == "__main__":
    print("All signed tetrahedron words, odd completions and actual Fano targets", fano_prices())
    print("Unmarked cographic contraction and the complete direct-split gap charges", oriented_charts())
