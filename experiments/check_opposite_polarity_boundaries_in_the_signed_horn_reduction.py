"""Price incompatible nominations in opposite-polarity regions before both physical splits."""

from collections import Counter
from itertools import product
from random import Random

from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from fork_trees_for_signed_horn_matching_regions import decode_nominations, opposite_polarity_regions
from many_retained_horn_heads_on_a_direct_signed_split import lift_split_work, rounded_split_work
from one_positive_seed_in_the_signed_sat_ring import split_work
from pinning_sparse_exceptions_in_signed_ternary_edge_constraints import is_exchange
from projecting_signed_horn_regions_to_matching_constraints import HornRegion


def extend_old(formula, tables, nominations, old):
    pins = {}
    for row, ports in zip(formula, nominations):
        chosen = next((v for literal, v in zip(row, ports) if old[abs(literal)] ^ (literal < 0)), None)
        pins.update({v: int(v == chosen) for v in ports})
    inside = {s: mask for s, mask in tables.items() if not is_exchange(mask)}
    if inside:
        region = HornRegion(inside)
        return pins | region.solve({v: bit for v, bit in pins.items() if v in region.index})
    return pins


def five_occurrence_banks():
    fibers = points = 0
    rng = Random(422715)
    for positives in range(6):
        formula = tuple((1 if j < positives else -1, 2*j+2, 2*j+3) for j in range(5))
        tables, choices = opposite_polarity_regions(formula)
        work = table_rows(tables)
        internal = {s: mask for s, mask in tables.items() if not is_exchange(mask)}
        region = HornRegion(internal) if internal else None
        for bits in product(range(2), repeat=5):
            pins = {row[0]: b for row, b in zip(choices, bits)}
            allowed = not (any(bits[:positives]) and any(bits[positives:]))
            assert (not region or region.bits(pins) is not None) == allowed
            fibers += 1
        names = sorted({v for s in tables for v in s})
        for _ in range(384):
            word = {v: rng.randrange(2) for v in names}
            raw = decode_nominations(formula, choices, word)
            assert loss(formula, raw) <= 2*loss(work, word)
            points += 1
        if positives == 3:
            word = dict.fromkeys(names, 1)
            for _, a, b in choices:
                word[a] = word[b] = 0
            assert loss(formula, decode_nominations(formula, choices, word)) == 2
            assert loss(work, word) == 1
    return fibers, points


def gap_images():
    old = tuple(literal_row((1, 2, 3), i) for i in range(8))
    controls = []
    rng = Random(917452)
    for formula in (old, old[:-1]+(old[0],)):
        exact = split_work(formula)
        assert set(Counter(abs(v) for row in exact for v in row).values()) == {5}
        values = lift_split_work(formula, {1: 1, 2: 1, 3: 1})
        target = loss(exact, values)
        tables, choices = opposite_polarity_regions(exact)
        work = table_rows(tables)
        word = extend_old(exact, tables, choices, values)
        assert loss(work, word) == target
        assert set(Counter(v for s in tables for v in s).values()) <= {1, 2}
        assert max(Counter(abs(v) for row in work for v in row).values()) <= 8
        assert 5*len(work) <= 52*len(exact)
        split = split_work(work)
        ring = encode(split)
        z = lift_split_work(work, word)
        raw = ring.extend(z)
        assert loss(split, z) == loss(ring.rows, raw) == target
        edits = 0
        for moves in (1, 3, 15, 100):
            changed = dict(raw)
            for v in rng.sample(sorted(raw), moves):
                changed[v] ^= 1
            decoded = ring.decode(changed)
            majority = rounded_split_work(work, decoded)
            read = decode_nominations(exact, choices, majority)
            a, b, c, d = loss(exact, read), loss(work, majority), loss(split, decoded), loss(ring.rows, changed)
            assert a <= 2*b and b <= 4*c and c <= 2*d
            edits += 1
        controls.append((len(exact), len(tables), len(work), len(split), len(ring.rows), target, edits))
    return controls


if __name__ == "__main__":
    print("All five-port bank words, pointwise readouts and a sharp two-for-one charge", five_occurrence_banks())
    print("Exact-five SAT inputs, native consistency rings and arbitrary local perturbations", gap_images())
