"""Exact small template searches, projection counterexamples, and literal words at both print sizes."""

from fractions import Fraction
from itertools import product
from math import comb
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_whole_component_pivot_laws import complete_corner_model, triangle_and_path
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_a_word_from_separated_component_banks import BankWordDecoder
from separated_banks_at_balanced_stars import BankPlacement, PlacementBounds, certified_scales, star_error
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from spreading_whole_compact_components import WholeComponentCover
from whole_component_pivot_laws import model_from_rows


def star(half):
    return model_from_rows([(1 if j < half else -1, 2+2*j, 3+2*j) for j in range(2*half)], half)


def exact_placement():
    model = star(1)
    layout = BankPlacement(model, 2, 1)
    alphabet = tuple(((a, 0, 0), (b, 0, 0)) for a, b in product(range(2), repeat=2))
    assert star_error(alphabet, 2, 1) == 0
    bounds = PlacementBounds(5, 2)
    sample = layout.find(1, 2, 2, bounds, Fraction(1, 4))
    assert star_error(sample, 2, 1) == Fraction(1, 4) and len(layout.rows) == 4
    saved = (tuple(layout.rows), layout.used_pairs.copy(), set(layout.incidence.edges))
    refuted, _ = layout.select(1, alphabet, 2, bounds, 0)
    assert refuted is None and (tuple(layout.rows), layout.used_pairs, set(layout.incidence.edges)) == saved
    connected = layout.connected_rows()
    out = model_from_rows(connected, 1)
    assert nx.is_connected(out.interaction) and not next(WholeComponentCover(out, 1).squares(), None)
    # Distinct connector leaves raise two old sites to the pivot degree; each gets its own pendant.
    assert len(connected) == 10
    costs = []
    used = sorted({abs(x) for _, a, b in layout.rows for x in (a, b)})
    for mask in range(256):
        ext = {v: (mask >> j) & 1 for j, v in enumerate(used)}
        empirical = literal_score(layout.rows, optimal_word(layout.rows, ext))
        old, loss, mean = BankWordDecoder(layout, ext).recover()
        assert loss == literal_score(model.rows, old) <= mean
        costs.append(abs(Fraction(empirical, 2)-mean))
    assert max(costs) == Fraction(1, 4)
    guarded = BankPlacement(model, 2, 1)
    first = guarded.entries(1, alphabet[0])
    guarded.add(first)
    neighbor = guarded.entries(1, alphabet[1])
    assert guarded.rejection(first, bounds) == "repeated bank pair"
    assert guarded.rejection(neighbor, PlacementBounds(1, 2)) == "saturated exterior"
    assert guarded.rejection(neighbor, PlacementBounds(5, 2)) == "short ordinary path"
    # Unused internal positions matter: conditioning both endpoints on the same bank kills the hit.
    layout = BankPlacement(model, 2, 2)
    bits = {layout.site(v, a, j): int((v == 2 and a == 1) or (v == 3 and a == 0))
            for v in range(2, 6) for a, j in product(range(2), repeat=2)}
    decoder = BankWordDecoder(layout, bits)
    c = layout.stars[1][0][0]
    assert decoder.critical_rate(c, 2, 3) == 0 and decoder.price([1]) == 0
    independent = Fraction(1, 2)**2
    return len(sample), len(connected), len(costs), max(costs), (0, independent)


def matching_counterexample():
    model = star(15)
    banks = 8
    layout = BankPlacement(model, banks, 1)
    ext = {}
    for i in range(banks):
        sample = []
        for k, (_, p, a, b) in enumerate(layout.stars[1]):
            j = (i+k) % banks
            sample.append((j, 0, 0))
            critical = (i < banks//2) == (p > 0)
            ext[layout.site(a, j, 0)] = int(not critical)
            ext[layout.site(b, j, 0)] = 0
        entries = layout.entries(1, sample)
        assert layout.rejection(entries, PlacementBounds(30, 4)) is None
        layout.add(entries)
    actual = literal_score(layout.rows, optimal_word(layout.rows, ext))
    old, decoded, price = BankWordDecoder(layout, ext).recover()
    exact = Fraction(sum(min(a, b)*comb(15, a)*comb(15, b) for a, b in product(range(16), repeat=2)), 2**30)
    assert actual == decoded == literal_score(model.rows, old) == 0 and price == exact
    return len(layout.rows), actual, price/30


def rectangle_floor():
    """Exhaust the right subsets and choose the optimal left subset from signed row sums."""
    records = []
    for n, density, concentrated in ((8, 1, False), (12, 2, False), (12, 3, False), (12, 2, True)):
        edges = [(0 if concentrated else u, (u+j) % n) for u in range(n) for j in range(density)]
        worst, best = 0, None
        for subset in range(1 << n):
            contribution = [-len(edges)*subset.bit_count()]*n
            for u, v in edges:
                if subset >> v & 1:
                    contribution[u] += n*n
            for sign in (1, -1):
                left = [u for u in range(n) if sign*contribution[u] > 0]
                score = sign*sum(contribution[u] for u in left)
                if score > worst:
                    worst, best = score, (set(left), subset)
        error = Fraction(worst, len(edges)*n*n)
        left, right = best
        observed = Fraction(sum(u in left and (right >> v & 1) for u, v in edges), len(edges))
        target = Fraction(len(left)*right.bit_count(), n*n)
        assert error == abs(observed-target) and 768*density*error**2 >= 1
        records.append((n, density, concentrated, str(error)))
    return records


def corner_decoder(rng):
    model = complete_corner_model()
    layout = BankPlacement(model, 2, 2)
    bits = {layout.site(v, a, j): rng.randrange(2) for names in model.sites.values() for v in names
            for a, j in product(range(2), repeat=2)}
    decoder = BankWordDecoder(layout, bits)
    raw, lost, initial = decoder.recover()
    assert lost == initial == literal_score(model.rows, raw) == 50
    # Conditioning a named component on either bank also preserves the exact old optimum.
    decoder.site_pins.clear()
    for c in model.sites:
        decoder.component_pins.clear()
        for a in range(2):
            decoder.component_pins[c] = a
            assert decoder.price(layout.stars) == 50
    return len(model.rows), lost, initial


def full_prints(rng):
    base = triangle_and_path()
    result = []
    for decorated in (False, True):
        printed = [r for block in print_native(base.rows, decorated)[2] for r in block]
        hidden, _ = transformed(printed, rng)
        rows, native_type, mapping = recover_printed_junctions(hidden)
        model = model_from_rows(rows)
        layout = BankPlacement(model, 5, 2)
        shared = max(model.sites, key=lambda c: len(model.sites[c]))
        for rank, p in enumerate(sorted(layout.stars)):
            table = []
            for i in range(layout.banks):
                sample = tuple(((i+rank*(c == shared)) % layout.banks, (i+abs(a)) % 2, (i+abs(b)) % 2)
                               for c, _, a, b in layout.stars[p])
                table.append(sample)
            kept, _ = layout.select(p, table, 5, PlacementBounds(8, 2))
            assert kept is not None
        full = layout.connected_rows()
        connected = model_from_rows(full)
        assert nx.is_connected(connected.interaction)
        assert not next(WholeComponentCover(connected, 1).squares(), None)
        newword = {abs(v): rng.randrange(2) for _, a, b in full for v in (a, b)}
        actual = literal_score(full, optimal_word(full, newword))
        raw, lost, initial = BankWordDecoder(layout, newword).recover()
        physical = _physical_word(hidden, rows, native_type, mapping, raw, lost)
        assert literal_score(hidden, physical) == lost <= initial
        result.append((len(full), actual, str(initial), lost, len(hidden), len(physical)))
    return result


def scales():
    output = []
    eta, tau = Fraction(1, 2**25), Fraction(1, 2**15)
    h = Fraction(27065987806868645, 288230376151711744)
    floor = ((h-80*eta)/(1+18*eta)-2*tau)/(1+2*tau)
    assert floor > Fraction(3,32)
    for e in (8, 200, 4096):
        log_size = 2**e
        R, q, M, kept, bounds = certified_scales(log_size, 15, 32, 2**(e//16), tau)
        assert 0 < kept < M and bounds.distance >= 5 and M-kept <= 2*tau*M
        if e == 4096:
            assert R*q < log_size
        output.append((e, R.bit_length(), q.bit_length(), bounds.distance))
    return output, str(floor)


if __name__ == "__main__":
    rng = Random(11429)
    print("Exact template, connectors, all fixed words, bank dependence", exact_placement(), flush=True)
    print("One balanced matching and the independent normalized price", matching_counterexample(), flush=True)
    print("Exact two-slot discrepancies and sparse-table floor", rectangle_floor(), flush=True)
    print("Whole-word decoder on the 2+2 fixed-gap control", corner_decoder(rng), flush=True)
    print("Connected 15+15 prints, lifted and decoded losses and sizes", full_prints(rng), flush=True)
    print("Logarithmic scales", scales(), flush=True)
