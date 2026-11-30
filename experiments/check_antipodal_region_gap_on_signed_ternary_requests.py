"""Price literal assignments to two-point regions through both SAT occurrence reductions."""

from collections import Counter
from itertools import combinations, product
from random import Random
from types import SimpleNamespace

from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from clause_transversals_from_signed_horn_region_queries import NominationRegions
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from many_retained_horn_heads_on_a_direct_signed_split import lift_split_work, rounded_split_work
from nonlinear_two_mode_gates_on_signed_clause_nominations import antipodal_nominations
from one_positive_seed_in_the_signed_sat_ring import split_work
from recovering_two_nomination_modes_from_signed_horn_pins import orientation_clauses, recovered_boxes
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def local_forced_prices():
    # Each bit can be forced zero, optional, or forced one in each of the two modes.
    scope = (1, 2, 3)
    signs = list(product(range(3), repeat=2))
    prices = {frozenset(): 11, frozenset((1, 2)): 4, frozenset((1, 3)): 7,
              frozenset((2, 3)): 3, frozenset(scope): 5}
    checked = 0
    for owners in ((0, 1, 2), (0, 1, 1), (0, 0, 0)):
        regions = [tuple(v for v, j in zip(scope, owners) if j == i) for i in range(max(owners)+1)]
        system = SimpleNamespace(center=dict.fromkeys(scope, 0), colors=[scope], weights=[prices[frozenset()]],
                                 regions=[(p, None) for p in regions])
        for options in product(signs, repeat=3):
            boxes = [[(set(v for v in group if options[v-1][mode] == 2),
                       set(v for v in group if options[v-1][mode] == 0)) for mode in (0, 1)] for group in regions]
            _, _, rows, costs, constant = orientation_clauses(system, boxes,
                                                               lambda s, a: prices[frozenset(a)])
            for modes in product(range(2), repeat=len(regions)):
                avail = [options[v-1][modes[owner]] for v, owner in zip(scope, owners)]
                forced = frozenset(v for v, state in zip(scope, avail) if state == 2)
                exact = min(prices.get(frozenset(v for v, bit in zip(scope, bits) if bit), 0)
                            for bits in product((0, 1), repeat=3)
                            if all(state == 1 or bit == (state == 2) for bit, state in zip(bits, avail)))
                picked = forced or frozenset([v for v, state in zip(scope, avail) if state][:1])
                word = dict(enumerate(modes, 1))
                price = constant+sum(w for row, w in zip(rows, costs) if loss([row], word))
                actual = prices.get(picked, 0)
                assert (exact == 0) == (price == 0) == (actual == 0) and exact <= actual <= price
                checked += 1
    return checked


def extend_old(formula, assignment, scopes, places, system):
    modes = dict(assignment)
    for j, row in enumerate(formula):
        select = scopes[4*j]
        first = next((k for k, lit in enumerate(row) if assignment[abs(lit)] ^ (lit < 0)), 0)
        for i, z in enumerate(select):
            modes[z] = int(i == first)
            v = row[i]
            dummy = scopes[4*j+1+i][2]
            modes[dummy] = int(i != first and (assignment[abs(v)] ^ (v < 0)))
    word = {abs(v): modes[name] ^ (v < 0) for name, group in places.items() for v in group}
    for ports, region in system.regions:
        inside = region.solve({v: word[v] for v in ports})
        assert inside is not None
        word.update(inside)
    return word


def read_old(places, word):
    return {name: int(2*sum(word[abs(v)] ^ (v < 0) for v in group) > len(group))
            for name, group in places.items()}


def gap_controls():
    base = tuple(literal_row((1, 2, 3), k) for k in range(8))
    rng = Random(296655)
    result = []
    for source in (base, base[:-1]+(base[0],)):
        formula = split_work(source)
        assert set(Counter(abs(v) for c in formula for v in c).values()) == {5}
        tables, requests, places = antipodal_nominations(formula)
        work = table_rows(tables)
        assert 5*len(work) == 244*len(formula)
        assert max(Counter(abs(v) for c in work for v in c).values()) == 12
        system = NominationRegions(signed_tables(work))
        boxes, _ = recovered_boxes(system)
        assert all(len(faces) == 2 and faces[0][0] == faces[1][1] and faces[0][1] == faces[1][0]
                   and set(faces[0][0]) | set(faces[0][1]) == set(ports)
                   for faces, (ports, _) in zip(boxes, system.regions))
        original = lift_split_work(source, {1: 1, 2: 1, 3: 1})
        full = extend_old(formula, original, requests, places, system)
        target = loss(formula, original)
        assert loss(work, full) == target == int(source == base)
        for _ in range(240):
            arbitrary = {v: rng.randrange(2) for v in full}
            rounded = read_old(places, arbitrary)
            assert loss(formula, rounded) <= 2*loss(work, arbitrary)
        split = split_work(work)
        ring = encode(split)
        lift = ring.extend(lift_split_work(work, full))
        assert loss(ring.rows, lift) == target
        for changes in (0, 1, 3, 19, 126, 503):
            edited = dict(lift)
            for v in rng.sample(sorted(edited), changes):
                edited[v] ^= 1
            y = ring.decode(edited)
            x = rounded_split_work(work, y)
            old = read_old(places, x)
            f, w, s, r = loss(formula, old), loss(work, x), loss(split, y), loss(ring.rows, edited)
            assert f <= 2*w and w <= 6*s and s <= 2*r
        result.append((len(formula), len(system.regions), len(work), len(ring.rows), target))
    return result


if __name__ == "__main__":
    print("All compulsory and optional mode prices, including shared modes", local_forced_prices())
    print("Opposite-promise two-point regions and three literal decoder inequalities", gap_controls())
