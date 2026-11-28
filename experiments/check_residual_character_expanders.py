"""Check native and guarded span cuts on two ways of using remote signed clauses."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random

from affine_orbit_tests_for_native_pair_merges import insert
from affine_path_uniform_filter import guarded
from check_affine_xor_path_evidence import direct_loss, satisfies
from check_native_loss_components import scrambled, seven, two_bit_cells
from check_residual_loss_after_xor_extraction import assignment
from guarded_cycle_after_wildcard_cancellation import GuardedCellCycle
from helper_summed_affine_switch_walk import CollapsedLaw
from random_column_bases_on_affine_sat import coordinate_forms
from reading_one_affine_path_syndrome import evidence, loss, syndrome_word
from residual_loss_after_xor_extraction import extract_packets, walsh_eighths
from sampler_local_views import mgg_edges
from sampling_separable_native_loss import split_characters
from trellis_for_residual_native_loss import NativeLossTrellis


def graph_rows(n, edges, cancel, promise=None):
    rows = []
    for i in range(n):
        a, b, c = range(3*i+1, 3*i+4)
        local = seven((a, b, c))
        if promise is not None:
            local = 2*(local + [(-a, -b, -c) if promise else (a, b, c)])
        rows.extend(local)
        if cancel:
            rows.append((-a, -b, 3*((i+1) % n)+3))
    for i, j in edges:
        a, b, other = 3*i+1, 3*i+2, 3*j+1
        fixed, wildcard = ((-a, -b), other) if cancel else ((-a, -other), b)
        rows.extend([(wildcard, *fixed), (-wildcard, *fixed)])
    return rows


def span(columns):
    pivots = {}
    for col in columns:
        insert(pivots, col)
    return pivots


def member(pivots, v):
    while v:
        bit = v.bit_length()-1
        if bit not in pivots:
            return False
        v ^= pivots[bit]
    return True


def cut_checks(units, edges, paths, rng):
    restricted = set(units)
    for route in paths.values():
        restricted.update(route)
        restricted.update(u ^ v for u, v in zip(route, route[1:]))
    samples = 0
    for _ in range(32):
        order = rng.sample(sorted(restricted), len(restricted))
        cut = sorted(order.index(u)+1 for u in units)[len(units)//2-1]
        first = set(order[:cut])
        left, right = span(first), span(order[cut:])
        used, matched = set(), []
        for edge in edges:
            i, j = edge
            if i in used or j in used or (units[i] in first) == (units[j] in first):
                continue
            route = paths[edge]
            for u, v in zip(route, route[1:]):
                if (u in first) != (v in first):
                    if v in first:
                        u, v = v, u
                    common = v if u ^ v in first else u
                    assert member(left, common) and member(right, common)
                    matched.append(common)
                    break
            used.update(edge)
        assert len(span(matched)) == len(matched) >= len(units)/80
        samples += len(matched)
    return samples


def check_graphs(rng):
    words = witnesses = 0
    for n, edges in ((4, list(combinations(range(4), 2))),
                     (16, sorted({tuple(sorted(e)) for e in mgg_edges(4)})),
                     (64, sorted({tuple(sorted(e)) for e in mgg_edges(8)}))):
        actual_units = [1 << (3*i) for i in range(n)]
        for cancel in (False, True):
            rows = graph_rows(n, edges, cancel)
            sys = extract_packets(rows)
            dim, forms = sys.coordinates()
            spectrum = walsh_eighths(sys.residual, forms)
            assert [len(b) for b, _ in split_characters(spectrum)] == [dim] == [2*n]
            units = [forms[3*i+1] >> 1 for i in range(n)]
            if not cancel:
                assert all(spectrum[u] < 0 for u in units)
                assert all(spectrum[units[i] ^ units[j]] == 2 for i, j in edges)
                paths = {e: tuple(units[v] for v in e) for e in edges}
                witnesses += cut_checks(units, edges, paths, rng)
            else:
                trellis = NativeLossTrellis(sys, width_limit=4)
                for printed in (rows, scrambled(rows, rng)):
                    model = NativeLossTrellis(extract_packets(printed), width_limit=4)
                    assert model.by_loss == trellis.by_loss
                    for _ in range(3):
                        assert 16*direct_loss(printed, model.draw_below(F(len(rows),16), rng)) < len(rows)
                # Inspect the actual guarded pair and helper singleton on each remote edge.
                gc = guarded(rows, 3*n, 1)
                slopes = {m for m, _ in coordinate_forms(gc)}
                routes = {}
                for e in edges:
                    i, j = e
                    old_row = (3*j+1, -(3*i+1), -(3*i+2))
                    slot = rows.index(old_row)
                    helper = 1 << (3*n+1+slot)
                    route = (actual_units[i], helper, actual_units[j])
                    assert all(u in slopes for u in route)
                    assert all(u ^ v in slopes for u, v in zip(route, route[1:]))
                    routes[e] = route
                witnesses += cut_checks(actual_units, edges, routes, rng)
            if n == 4:
                hist = Counter()
                for u in range(1 << dim):
                    w = assignment(forms, u)
                    occupied = [w[3*i+1] for i in range(n)]
                    local = sum(w[3*i+1] or w[3*i+2] for i in range(n))
                    if cancel:
                        local = direct_loss(two_bit_cells(n, True), w)
                        remote = sum(w[3*i+1] and w[3*i+2] for i, _ in edges)
                    else:
                        remote = sum(occupied[i] and occupied[j] for i, j in edges)
                    assert direct_loss(rows, w) == local + remote
                    hist[local+remote] += 1
                    words += 1
                assert NativeLossTrellis(sys).by_loss == hist
    return words, witnesses


def sector_checks(rng):
    compared = draws = 0
    for promise in (False, True):
        small = graph_rows(3, list(combinations(range(3), 2)), True, promise)
        # Preserve the old guard head position through the signed relabeling.
        name = [0]+rng.sample(range(1, 10), 9)
        gauge = [1]+[rng.choice((-1, 1)) for _ in range(9)]
        small = [tuple(name[abs(v)]*gauge[abs(v)]*(1 if v > 0 else -1) for v in row) for row in small]
        rng.shuffle(small)
        for eps in (F(1, 3), F(2, 5)):
            local = CollapsedLaw(small, eps, 2)
            cycle = GuardedCellCycle(small, eps, 2)
            for y, mass in enumerate(cycle.masses()):
                assert mass == sum(local.weight(w, y) for w in range(1 << 9))
                compared += 1 << 9
            for _ in range(6):
                y, old, full, syndrome = cycle.draw(rng)
                printed = guarded(small, 9, 2)
                assert syndrome == syndrome_word(printed, full) and satisfies(evidence(printed), syndrome)
                assert all(old[v] == ((full >> (v-1)) & 1) for v in old)
                assert syndrome.bit_count() == 3*len(printed) + 4*loss(printed, full)
                assert (syndrome & 1) == 1-y
                draws += 1

        # The two lists here have identical scopes and meet the registered 32-row calibration.
        n = 8
        edges = sorted({tuple(sorted((i, (i+1) % n))) for i in range(n)} | {(i, i+4) for i in range(4)})
        rows = graph_rows(n, edges, True, promise)
        assert len(rows) == 160
        stages = GuardedCellCycle(rows, F(1, 2**356))
        mass = stages.masses()
        assert mass[1-int(promise)] * 2**(6*len(rows)) < sum(mass)
        y, _, full, syndrome = stages.draw(rng)
        guards = guarded(rows, 3*n, len(rows)//32)
        assert syndrome.bit_count() == 3*len(guards) + 4*loss(guards, full) and (syndrome & 1) == 1-y
        draws += 1
    return compared, draws


if __name__ == "__main__":
    rng = Random(995260)
    words, witnesses = check_graphs(rng)
    print(f"{words} literal graph losses, {witnesses:,} common independent characters on finite cuts")
    atoms, draws = sector_checks(rng)
    print(f"{atoms:,} exact guard-sector summands, {draws} complete reference draws on both promises")
