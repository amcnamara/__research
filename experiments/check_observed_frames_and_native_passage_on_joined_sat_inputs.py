"""Exact local laws and old/new complete words on the same joined planar prints."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import forced_tail, physical_pins
from check_independent_field_errors_on_original_planar_sat_vertices import registered_inventory, registered_literal_replay
from check_joined_planar_sat_boundary_multiplicities import first_law, joined_triangles, ring_chain
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from check_sat_loss_at_five_row_junctions import print_native
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_planar_sat_ground_counts_at_received_cuts import JoinedReference, NumberedJoinedSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import (
    CUTOFF, FLOOR, MU, ONE_CHARACTER, PAIR_CHARACTER, ObservedFramePrices, pinned_price,
)
from repairing_named_parity_fibers_at_the_original_sat_verifier import NativeParityRepair
from signed_cut_or_clique_forest_on_ordinary_triples import lift_named_word
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def exact_pinned_means():
    # Count all free assignments by failures and total sign parity, ignoring the
    # unused free names only when there actually is at least one such name.
    tables = {}
    for a, b in product(range(16), repeat=2):
        counts, totals = [0, 0], [0, 0]
        for i, j in product(range(a+1), range(b+1)):
            for k in range(31-a-b):
                mult = comb(a, i)*comb(b, j)*comb(30-a-b, k)
                parity = (i+j+k) % 2
                counts[parity] += mult
                totals[parity] += mult*min(i, j)
        assert counts == [1 << 29]*2
        tables[a, b] = [Fraction(t, n) for t, n in zip(totals, counts)]
        assert tables[a, b] == [pinned_price(a, b, sign) for sign in (1, -1)]
    for pin_parity in range(2):
        f = {key: comb(15,key[0])*comb(15,key[1]) for key in tables if sum(key) % 2 == pin_parity}
        assert sum(f.values()) == 1 << 29
        assert sum(mult*min(tables[key]) for key, mult in f.items()) == (1 << 29)*FLOOR
        assert sum(mult*max(tables[key]) for key, mult in f.items()) == (
            (1 << 29)*(MU+(3 if pin_parity == 0 else -1)*PAIR_CHARACTER))
    assert ONE_CHARACTER == (1 << 30)*PAIR_CHARACTER
    assert FLOOR-CUTOFF > Fraction(46, 10000) > Fraction(2, 512)
    print("512 free/pinned mean checks, expected lower envelope at both fixed pin parities", FLOOR, flush=True)


def triangle_maxima():
    half = (1 << 15)-1
    full = (1 << 30)-1
    def price(u, v, neg):
        bad = full ^ ((u ^ neg) | v)
        return min((bad & half).bit_count(), (bad >> 15).bit_count())
    maxima = []
    witnesses = []
    for triple in range(8):
        menus = []
        for k in range(3):
            bit = (triple >> k) & 1
            menus.append([bit]+[(bit ^ 1) | (1 << j) for j in range(1, 30)])
        best, word = max((price(c,p,1)+price(c,d,0)+price(d,p,1), (p,c,d))
                         for p,c,d in product(*menus))
        maxima.append(best)
        witnesses.append(word)
    assert maxima == [43, 43, 43, 42, 43, 42, 44, 42]
    print("216000 three-pin extremal assignments; maxima in p,c,d bit order", maxima, flush=True)
    return witnesses


def strict_frozen_control(witnesses):
    graph = nx.MultiGraph()
    graph.add_edges_from([(0, 1)]*3)
    blocks, registered = registered_inventory(graph)
    for repeats in (3, 4):
        stars = []
        for u, v, target, mult in registered:
            slots = [site for pair in zip(blocks[u], blocks[v], strict=True) for site in pair]
            if target == 0:
                slots[0] *= -1
            m = mult if mult == 1 else repeats*(mult//35)
            stars.extend([(0, slots)]*m)
        rows = ordinary_rows(stars)
        for field in (0, 1):
            raw = {}
            pin_words = witnesses[7*field]*2
            for block, bits in zip(blocks, ((1 << 30)-1, (1 << 30)-1)+pin_words, strict=True):
                raw.update((v, (bits >> j) & 1) for j,v in enumerate(block))
            optimized = optimal_word(rows, raw)
            for decorated in (False, True):
                native = [c for clauses in print_native(rows, decorated)[2] for c in clauses]
                full = lift_named_word(rows, optimized, decorated)
                got = literal_loss(native, full, set(full))
                assert got == 2*(43-field)
                assert (got < CUTOFF*len(stars)) == (repeats == 4)
                print("sharp fixed-pin cutoff", repeats, field, decorated, len(stars), len(native), got, flush=True)


def all_parity_extrema():
    graph = nx.MultiGraph()
    graph.add_edges_from([(0, 1)]*3)
    checked = 0
    for decorated in (False, True):
        case = independent_set_print(graph, decorated, repeats=4, seed=71057+decorated)
        receiver = NumberedFewFieldSAT(case.native.printed)
        reader = ObservedFramePrices.received(receiver)
        free = [m for m in reader.bundles if not m & reader.pinned]
        contacts = {groups[0]: ends[1] for kind, groups, ends, _ in reader.tables if kind == 1}
        assert len(contacts) == len(free) == 2
        for exceptional in range(4):
            frame = Random(771+exceptional).getrandbits(240)
            for j, (_, end) in enumerate(sorted(contacts.items())):
                bad = (exceptional >> j) & 1
                for site, sign in end:
                    frame = (frame & ~(1 << site)) | ((bad ^ sign) << site)
            menus = []
            for choice in range(4):
                word = frame
                for j, mask in enumerate(free):
                    if (choice >> j) & 1:
                        word ^= mask & -mask
                menus.append(sum(reader.prices(word).conditional))
            low, high = reader.extreme_parity_words(frame)
            assert [sum(reader.prices(x).conditional) for x in (low, high)] == [min(menus), max(menus)]
            if exceptional == 3:
                base = sum(reader.prices(frame).lower)
                assert min(menus)-base == 4*PAIR_CHARACTER*12
            for x in (low, high):
                cost, full = receiver.native.complete(x)
                assert cost == sum(reader.prices(x).actual) == literal_loss(case.native.printed, full, set(full))
            checked += len(menus)
    print("all 32 coherent spin means on parallel signed received prints, including adjacent exceptional pins",
          checked, flush=True)


def summarize(reader, word):
    fixed = reader.section(word)
    refixed = reader.section(word, adjust_pins=True)
    for mask in reader.bundles:
        assert (mask & (word ^ fixed)).bit_count() % 2 == 0
        assert (mask & (word ^ refixed)).bit_count() % 2 == 0
    assert not ((word ^ fixed) & reader.pinned or (word ^ refixed) & ~reader.pinned)
    prices = [reader.prices(x) for x in (word, fixed, refixed)]
    a, b, c = prices
    assert b.actual == (0, 0, a.actual[2])
    assert c.actual == (a.actual[0], 0, 0)
    assert (a.conditional, a.lower, a.upper) == (b.conditional, b.lower, b.upper)
    assert c.conditional == (a.conditional[0], 0, 0)
    lo, hi = reader.extreme_parity_words(word)
    low_mean, high_mean = [sum(reader.prices(x).conditional) for x in (lo, hi)]
    assert sum(a.lower) <= low_mean <= sum(a.conditional) <= high_mean <= sum(a.upper)
    for cost in prices:
        assert sum(cost.lower) <= sum(cost.conditional) <= sum(cost.upper)
    print("multiplicities; initial/fixed pins repair/alternative frame subtotals",
          reader.multiplicities, [p.actual for p in prices], "observed spin-uniform mean interval",
          [float(x) for x in (low_mean, sum(a.conditional), high_mean)],
          "threshold", float(CUTOFF*sum(reader.multiplicities)), flush=True)
    return tuple(zip((word, fixed, refixed), prices))


def shuffled():
    old, field = ring_chain(1, 2)
    rich, _ = triangle_rich_cubic(old)
    for decorated in (False, True):
        case = independent_set_print(rich, decorated, repeats=1, seed=18947+decorated)
        pins = physical_pins(case, case.frame(field, Random(2531)))
        printed = case.native.printed
        del case
        receiver = NumberedJoinedSAT(printed)
        ref = receiver.condition(receiver.read_pins(pins))
        logical = forced_tail(ref.spins)
        word = ref.lift(ref.spins.parities(logical), Random(38237))
        reader = ObservedFramePrices.received(receiver)
        previous = NativeParityRepair(receiver.native, range(len(receiver.native.rows)), len(rich))
        observed = summarize(reader, word)
        true_pins = receiver.fibers.pinned
        source = errors_at(receiver.fibers.records, word)
        for i, (new, price) in enumerate(observed):
            assert errors_at(receiver.fibers.records, new) == source
            loss, full = receiver.native.complete(new)
            assert sum(price.actual) == loss == literal_loss(receiver.native.printed, full, set(full))
            assert previous.canonical(full) == new
            if i < 2:
                assert all(full[v] == bit for v, bit in pins.items())
            if i == 0:
                assert loss == (11803 if decorated else 11981)
                prior = previous.repair(full)
                assert prior.method == "pure" and prior.canonical == observed[1][0]
                assert prior.loss == sum(observed[1][1].actual)
                assert literal_loss(receiver.native.printed, prior.physical, set(prior.physical)) == prior.loss
                del prior
            if i == 2:
                frame2 = receiver.condition(new & true_pins)
                assert frame2.loss_shift == ref.loss_shift and frame2.spins.field == ref.spins.field
                # The entire signed energy polynomial and its named multiplicity coincide.
                # At short repetition a numerical call to relative_partition may enumerate
                # all 2^34 old configurations even when the two polynomials are identical.
                for key in ("q", "n", "ends", "nodes", "offsets", "floor", "g"):
                    assert getattr(frame2.spins, key) == getattr(ref.spins, key)
                again = frame2.lift(ref.spins.parities(logical), Random(38237))
                assert again == new
                del frame2
            del full
        print("received independently shuffled print", decorated, len(receiver.native.printed),
              "unchanged earlier free repair and common random lift verified", flush=True)
        del receiver, ref, reader, previous, printed


def registered():
    old = joined_triangles()
    rich, _ = triangle_rich_cubic(old)
    n = len(rich)
    field = first_law().field
    blocks, factors = registered_inventory(rich)
    masks = [sum(1 << (j-1) for j in block) for block in blocks]
    records = [(masks[u] | masks[v], t) for u, v, t, m in factors for _ in range(m)]
    fibers = BufferedSitePrograms(records, 120*n, n)
    frame = Random(18297).getrandbits(120*n)
    for i, mask in enumerate(masks[n:]):
        if (frame & mask).bit_count() % 2 != ((field >> (i//3)) & 1):
            frame ^= mask & -mask
    ref = JoinedReference(fibers, frame, grid_weight(COLD_CELL))
    banks = Counter()
    for u, v, target, m in factors:
        pairs = list(zip(blocks[u], blocks[v], strict=True))
        if target == 0:
            a, b = pairs[0]
            pairs[0] = (-a, b)
        banks[tuple(pairs[:15]), tuple(pairs[15:])] += m
    reader = ObservedFramePrices(masks, fibers.pinned, banks)
    positive = forced_tail(ref.spins)
    originals = [ref.draw(Random(722510)), ref.lift(ref.spins.parities(positive), Random(722511))]
    for sample, expected in zip(originals, (294690, 292359), strict=True):
        observed = summarize(reader, sample)
        assert sum(observed[0][1].actual) == expected
        logical = sum(((sample & mask).bit_count() % 2) << i for i, mask in enumerate(masks[:n]))
        for word, price in observed:
            assert errors_at(records, word) == errors_at(records, sample)
            got = registered_literal_replay(rich, field, logical, original_vertices=len(old), named_exterior=word)
            assert got == sum(price.actual)
        near = sample
        for step in range(2):
            near, gain = best_two_bit_move(reader, near)
            price = sum(reader.prices(near).actual)
            print("best local pair at registered frame", expected, step+1, gain, price, flush=True)
            if price < CUTOFF*len(records):
                break
        assert price < CUTOFF*len(records)
        edits = (near ^ sample).bit_count()
        assert (edits-2)*5*ref.repeats <= expected-CUTOFF*len(records) and edits in (2,4)
        assert errors_at(records, near) == errors_at(records, sample) and (near ^ sample) & fibers.pinned == 0
        assert registered_literal_replay(rich, field, logical, original_vertices=len(old), named_exterior=near) == price
        print("minimum named edits to pass, canonical one-based sites", edits,
              [i+1 for i in range(120*n) if ((near ^ sample) >> i) & 1], flush=True)


def best_two_bit_move(reader, word):
    """Choose one parity-preserving pair by its actual weighted native improvement."""
    gains = Counter()
    half = (1 << 15)-1
    def loss(bits):
        return min((bits & half).bit_count(), (bits >> 15).bit_count())
    for kind, _, ends, weight in reader.tables:
        if kind == 2:
            continue
        false = [sum((((word >> site) & 1) ^ sign) << j for j,(site,sign) in enumerate(end)) for end in ends]
        before = loss(false[0] & false[1])
        for e in range(2-kind):
            for j, (a, _) in enumerate(ends[e]):
                for k in range(j):
                    b = ends[e][k][0]
                    after = loss((false[e] ^ (1 << j) ^ (1 << k)) & false[1-e])
                    gains[min(a,b),max(a,b)] += weight*(before-after)
    best = max(gains.values())
    a, b = min(pair for pair, gain in gains.items() if gain == best)
    return word ^ (1 << a) ^ (1 << b), best


if __name__ == "__main__":
    exact_pinned_means()
    strict_frozen_control(triangle_maxima())
    all_parity_extrema()
    shuffled()
    registered()
