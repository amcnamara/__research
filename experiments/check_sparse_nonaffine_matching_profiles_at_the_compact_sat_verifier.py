"""Replay the pair-swap controls on signed inputs, exact tables and the original folded price."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from affine_component_profiles_for_three_shore_sat_matchings import (
    color_profile, component_edges, component_matching, lift_affine_tables,
)
from affine_product_side_search import bit_rank
from check_affine_component_profiles_on_signed_sat_matchings import linked_cells, ranks
from check_compact_sat_words_from_four_row_cores import received_trace
from check_every_named_edge_in_matching_profile_determinants import full_weight_join
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from pair_multiplicities_and_nearest_profiles_on_compact_sat_matchings import (
    compact_multiplicity_word, compact_profile_word, nearest_matching,
    optimal_subset_for_labels, small_table, tables_for_projection,
)
from projected_clause_labels_on_the_compact_sat_source import power_enclosure, tuple_price_enclosure
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows, projection, rainbow_word
from three_shore_sat_matching_by_independent_color_parities import ranked_matching


def swapped_cells(k, patches):
    """Each pair starts at 0 mod 4. Its second core edge is either 01 or 22."""
    assert k >= 8 and k % 4 == 0
    assert len({i for i, _ in patches}) == len(patches)
    q, original = linked_cells(k)
    rows = list(original)
    for i, last in patches:
        assert i in range(0, k, 4) and last in (0, 6)
        a, b = 27*i, 27*(i+1)+last
        rows[a], rows[b] = (*rows[a][:2], rows[b][2]), (*rows[b][:2], rows[a][2])
    return q, rows


def is_cover(q, triples, chosen):
    return chosen is not None and len(chosen) == q and all(
        len({triples[e][s] for e in chosen}) == q for s in range(3))


def all_maxima(q, triples):
    """Independently enumerate every maximum-weight XZ permutation in each small component."""
    choices = []
    for part in component_edges(triples, range(3*q), 0, 2):
        names = sorted({triples[e][0] for e in part})
        assert set(names) == {triples[e][2] for e in part}
        weight = Counter((triples[e][0], triples[e][2]) for e in part)
        scores = {}
        for perm in permutations(names):
            pairs = tuple(zip(names, perm, strict=True))
            if all(weight[p] for p in pairs):
                scores[perm] = sum(weight[p] for p in pairs)
        local = []
        for perm, score in scores.items():
            if score == max(scores.values()):
                kept = set(zip(names, perm, strict=True))
                local.append({e for e in part if (triples[e][0], triples[e][2]) in kept})
        choices.append(local)
    checked = 0
    for selected in product(*choices):
        matching, _ = projection(triples, set().union(*selected), 0, 1)
        assert is_cover(q, triples, matching)
        checked += 1
    return checked


def reduce_mask(mask, pivots):
    for pivot in pivots:
        mask = min(mask, mask ^ pivot)
    return mask


def capped_residual_join(tables, q):
    """Enumerate reachable quotient sums up to the incumbent cap, then lift real named edges."""
    affine, other = [], []
    directions = []
    target = (1 << q)-1
    for table in tables:
        origin = min(table)
        target ^= origin
        basis = bit_rank(p ^ origin for p in table)
        if len(table) == 1 << len(basis):
            affine.append(table)
            directions.extend(basis)
        else:
            other.append((origin, table))
    pivots = sorted(bit_rank(directions), reverse=True)
    choices = [{reduce_mask(p ^ origin, pivots): p for p in table} for origin, table in other]
    for group in choices:
        assert len(group) != 1 << len(bit_rank(group)), "this control would admit another affine absorption"
    rank = len(bit_rank(mask for group in choices for mask in group))
    if rank > 2*q.bit_length():
        return rank, None
    reachable = {0}
    parents = []
    for group in choices:
        layer = {}
        for previous in reachable:
            for delta, p in group.items():
                layer.setdefault(previous ^ delta, (previous, p))
        parents.append(layer)
        reachable = layer.keys()
    state = reduce_mask(target, pivots)
    assert state in reachable
    singletons = []
    for (_, table), layer in zip(reversed(other), reversed(parents), strict=True):
        state, p = layer[state]
        singletons.append({p: table[p]})
    status, matching = lift_affine_tables(affine+singletons, q)
    assert status == "perfect"
    return rank, matching


def local_and_global():
    checked, maxima, lifts, joins = 0, 0, 0, 0
    configs = [(8, tuple((4*j, v) for j, v in enumerate(values) if v is not None))
               for values in product((None, 0, 6), repeat=2) if values != (None, None)]
    configs += [(k, tuple((i, v) for i in range(0, k, 8)))
                for k in (24, 48) for v in (0, 6)]
    configs.append((24, ((0, 6), (8, 0), (12, 6))))
    for k, patches in configs:
        t = len(patches)
        mixed = sum(v == 6 for _, v in patches)
        q, triples = swapped_cells(k, patches)
        assert len({row[1:] for row in triples}) == 3*q
        info = ranks(q, triples)
        assert [v[:2] for v in info] == [(2*k-2+t, k), (8*k-2, 7*k-t), (k-1+t, 1)]
        count = all_maxima(q, triples)
        assert count == 2**(t-mixed)
        maxima += count
        for a, b in ((0, 1), (0, 2)):
            parts = component_edges(triples, range(3*q), a, b)
            tables = [small_table(triples, part, a, b) for part in parts]
            for table in tables:
                for point, match in table.items():
                    assert point == color_profile(triples, match, 3-a-b) and point.bit_count() == len(match)
                    assert len(match) == len({triples[e][a] for e in match}) == len({triples[e][b] for e in match})
                    lifts += 1
            assert lift_affine_tables(tables, q)[0] == full_weight_join(tables, q)[0] == "nonaffine"
            if b == 1:
                assert Counter(map(len, tables)) == Counter({4: k-2*t, 5: 2*t})
            else:
                assert all(len(table) == {1: 3, 2: 5, 3: 8, 4: 13}[len(part)//3]
                           for part, table in zip(parts, tables, strict=True))
            rank, exact = capped_residual_join(tables, q)
            assert rank == (5*t-2 if b == 1 else 8*k-2)
            if rank <= 2*q.bit_length():
                assert is_cover(q, triples, exact)
                joins += 1
            chosen, distance, holes = nearest_matching(q, triples, a, b)
            if b == 1:
                assert distance == 4*t-2*mixed and holes == mixed
                assert max(Counter(triples[e][2] for e in chosen).values()) == (2 if mixed else 1)
            else:
                assert holes >= 2*k
        checked += 1
    return checked, maxima, lifts, joins


def subset_prices():
    """Enumerate subsets of each projected word, including all triple-occupancy classes."""
    counts = Counter()
    for coloring in ((0, 0, 0, 1, 1, 1, 2, 2, 2), (0, 0, 1, 2, 2, 0, 1, 1, 2),
                     (0, 1, 2, 1, 2, 0, 2, 0, 1)):
        triples = [(e//3, e%3, z) for e, z in enumerate(coloring)]
        model = RainbowSource(printed_rows(3, triples))
        for a, b in combinations(range(3), 2):
            for chosen in combinations(range(9), 3):
                if any(len({model.triples[e][side] for e in chosen}) != 3 for side in (a, b)):
                    continue
                _, paid = optimal_subset_for_labels(model, chosen)
                assert paid == min(model.label_price(subset) for size in range(4)
                                   for subset in combinations(chosen, size))
                amounts = Counter(model.triples[e][3-a-b] for e in chosen)
                hist = Counter(amounts.values())
                expected = hist[2]+(3 if (a,b) == (0,1) else 2)*hist[3]
                assert paid == expected
                counts[(a,b) == (0,1), hist[3]] += 1
    assert counts[True, 1] and counts[False, 1]
    return sum(counts.values())


def calibrated_prices():
    eta = Fraction(1, 2**25)
    assert power_enclosure(Fraction(2024, 2025), 15_000, 64)[1] < Fraction(97999, 10**8)
    for u, low, high in ((10_000, 928409, 928443), (50_000_000_001, 939023, 939057),
                         (71_000_000_000_001, 939023, 939057)):
        lo, hi = tuple_price_enclosure((1941, 3, 0), u, 52)
        lo -= 55*eta+eta**2/(4*(1-eta))
        hi += 55*eta
        assert Fraction(low, 10**7) < lo <= hi < Fraction(high, 10**7)
        assert hi < Fraction(3,32) if u == 10_000 else lo > Fraction(3,32)
        print("full normalized loss", u, float(lo), float(hi))


def signed_case(k, endpoint, seed, native):
    q, triples = swapped_cells(k, [(i, endpoint) for i in range(0, k, 8)])
    rows, _ = transformed(printed_rows(q, [(y, z, x) for x, y, z in triples]), Random(seed))
    model = RainbowSource(rows)
    pair, selected, weighted = compact_multiplicity_word(rows)
    best, nearest = compact_profile_word(rows)
    flow = model.source.robust_word().word
    assert is_cover(q, model.triples, selected)
    named = (weighted, nearest, flow)
    raw = [literal_score(rows, w) for w in named]
    hist = [model.source.labels.consensus(model.source.labels.nearest_labels(w))[0] for w in named]
    holes = 0 if endpoint == 0 else k//8
    assert raw[:2] == [0, holes] and best[0] == holes
    assert hist[:2] == [(81*k, 0, 0), (81*k-holes, holes, 0)]
    assert ranked_matching(q, model.triples).status == "rank cap"
    assert component_matching(q, model.triples).status == "nonaffine or over cap"
    old = rainbow_word(model.triples, q)
    assert (old is not None) == (seed == 966111)
    if old is not None:
        old_matching, _ = old
        assert is_cover(q, model.triples, old_matching) and literal_score(rows, model.old_word(old_matching)) == 0
    print("signed", k, endpoint, seed, pair, best[:4], raw, hist)
    if native:
        zero, one, two = hist[-1]
        collision_base = 1-Fraction(8*one+12*two, 25*(zero+one+two))
        assert power_enclosure(collision_base, 10_000, 64)[1] < Fraction(97999, 10**8)
        received_ranks = []
        for a, b in combinations(range(3), 2):
            acquired = tables_for_projection(q, model.triples, a, b)
            if acquired is None:
                continue
            rank, exact = capped_residual_join([table for _, table in acquired], q)
            received_ranks.append(rank)
            if exact is not None:
                assert is_cover(q, model.triples, exact) and literal_score(rows, model.old_word(exact)) == 0
        assert sorted(received_ranks) == [5*(k//8)-2, 8*k-2]
        assert raw[-1] == {24: 351, 48: 717}[k]
        for decorated in (False, True):
            scores = [complete_native(rows, w, decorated) for w in named]
            assert [s[2] for s in scores] == raw
            assert {s[1] for s in scores} == {len(rows)*(25 if decorated else 19)}
            print("direct", decorated, scores)
        trace = received_trace(model.source, Random(52961), core_weight=3,
                               supplied_old=weighted, compare_old_words=(nearest, flow))
        default, flow_price = (30, 11) if k == 24 else (34, 14)
        assert trace == (750, 12, [(n, 0, default, 0, flow_price) for n in (14250, 18750)])
        print("supported", trace)


if __name__ == "__main__":
    print("families, all maximum pairings, named profiles, exact quotient lifts", local_and_global(), flush=True)
    print("projected-subset minima", subset_prices(), flush=True)
    calibrated_prices()
    for edge in (0, 6):
        for seed in (966110, 966111, 966112):
            signed_case(24, edge, seed, seed == 966110)
    signed_case(48, 6, 966110, True)
