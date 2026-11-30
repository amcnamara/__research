"""Check the relative coordinate law, cut price, whole-star symmetry and two literal selection keys."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import numbered_rows, old_chain, path_inventory
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import connect_and_complement
from fitting_numbered_sat_quartets_on_exterior_pair_blocks import PairBlocks, fit_bundle_quartets, numbered_bundle_pair
from fractional_pieces_on_contaminated_numbered_sat_quotients import Packing, first_hit_partition
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from nonlocal_five_clause_exchanges_on_a_stub_expander import exchange_inventory, exchanged_source
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import (
    bank_counts, complete_literal_word, first_occurrence_frame, quartet_loss,
)


def coordinates():
    graphs = words = parities = 0
    all_edges = tuple(combinations(range(5), 2))
    for mask in range(1, 1 << len(all_edges)):
        edges = [edge for j, edge in enumerate(all_edges) if (mask >> j) & 1]
        blocks = PairBlocks(edges)
        quads = {}
        for e, f in combinations(edges, 2):
            if set(e).isdisjoint(f):
                q = tuple(sorted(e+f))
                outer, bits = blocks.project(q)
                assert set(outer) == {blocks.edge_block[e], blocks.edge_block[f]}
                assert set(bits) == set(blocks.edge_bits[e]) ^ set(blocks.edge_bits[f])
                quads[q] = bits
        for x in range(32):
            rel = {}
            for sites, bits in zip(blocks.sites, blocks.bits, strict=True):
                for v, bit in zip(sites[1:], bits, strict=True):
                    rel[bit] = ((x >> v) ^ (x >> sites[0])) & 1
            actual = blocks.lift(rel)
            for part in blocks.components:
                assert all(actual[v] == (((x >> v) ^ (x >> min(part))) & 1) for v in part)
            for q, bits in quads.items():
                assert sum(actual[v] for v in q) % 2 == sum(rel[i] for i in bits) % 2
            words += 1
            parities += len(quads)
        graphs += 1
    print("All five-site graphs, full words, projected quartets", graphs, words, parities, flush=True)


def weights_and_caps():
    rng = Random(774711)
    edges = [(0,1),(1,2),(0,2),(2,3),(3,4),(2,4),(4,5),(6,7)]
    scopes = sorted({tuple(sorted(e+f)) for e, f in combinations(edges, 2) if set(e).isdisjoint(f)})
    cases = outer = omitted = 0
    for _ in range(13):
        counts = {s: {b:rng.randrange(1, 9) for b in (0,1)} for s in scopes}
        lower = min(quartet_loss(counts, dict(enumerate(bits))) for bits in product((0,1), repeat=8))
        total = sum(sum(w.values()) for w in counts.values())
        for cap, settle in product((1, 2, 3, 4, 6, 9), (False, True)):
            fit = fit_bundle_quartets(counts, edges, cap, settle=settle)
            assert fit.measured_loss == quartet_loss(counts, fit.word) <= lower+fit.cut_weight+fit.excluded_weight
            assert max(fit.part_bits, default=0) <= cap and fit.internal_loss <= lower
            assert fit.unary_weight+fit.binary_weight+fit.excluded_weight+fit.settled_weight == total
            if fit.binary_weight:
                deficit = 1-fit.packed_weight/fit.binary_weight
                assert fit.cut_weight <= fit.expected_cut <= fit.binary_weight*2*deficit/(1+deficit)
            omitted += fit.excluded_weight > 0
            outer += fit.binary_weight > 0
            cases += 1
    # One biconnected block can be over budget even though a wrong hypothesis has passed its rank test.
    edges = list(combinations(range(5), 2))
    qs = list(combinations(range(5), 4))
    bad = {s: {int(s == qs[0]): 1} for s in qs}
    rejected = fit_bundle_quartets(bad, edges, 3)
    assert rejected.excluded_weight == 5 and rejected.settled_weight == 0
    good = {s: {0:2, 1:1} for s in qs}
    solved = fit_bundle_quartets(good, edges, 1)
    assert solved.settled_weight == 15 and solved.measured_loss == 5 and not solved.part_bits
    unary = fit_bundle_quartets(bad, edges, 4)
    assert unary.unary_weight == 5 and unary.binary_weight == 0 and unary.measured_loss == 1
    for i in range(33):
        keep = F(i, 32)
        piece = frozenset((0,1))
        packing = Packing({piece:keep} if keep else {}, keep, keep, {})
        _, cost = first_hit_partition({(0,1):1}, packing)
        assert cost == 2*(1-keep)/(2-keep)
    eps = F(1,2**25)
    ratio = (1+eps)**2/(1-eps)/(1-2*eps)
    cycle = F(1,10**6)
    for raw, cap in ((F(8,45), F(137,50)), (F(1,600),F(6,125))):
        d = ratio*raw+F(1,1024)
        price = F(2475,274)*(2*d/(1+d)+(1+cycle)*F(1,2**49))/(1-cycle)
        assert price < cap < F(45,16)
    assert omitted and outer
    print("Cap/settling fits, charged large blocks, binary residuals, exact over-cap control", cases, omitted, outer,
          solved.settled_weight, flush=True)


def two_draw_anchors():
    """Use an actual degree-preserving signed exchange with two or three distant home cores."""
    cores = 120
    marked = (10, 45, 85)
    original = old_chain(cores)
    records = len(original)
    total = 0
    for three_homes in (False, True):
        rows = list(original)
        for t, i in enumerate(marked):
            new = [i, marked[(t+1) % 3], marked[(t+2) % 3]] if three_homes else [i, i, marked[(t+1) % 3]]
            row = original[5*i+2]
            rows[5*i+2] = tuple((1 if v > 0 else -1)*(3*j+slot+1) for slot,(v,j) in enumerate(zip(row,new)))
        assert all(len(set(map(abs, row))) == 3 and any(v > 0 for v in row) for row in rows)
        assert Counter(abs(lit) for row in rows for lit in row) == Counter({v:5 for v in range(1,3*cores+1)})
        homes = lambda v: (abs(v)-1)//3
        unsafe = Counter()
        for j, row in enumerate(rows):
            # Choose a site in the largest local cluster. The key uses only the unsigned scope.
            anchor = min(map(abs,row), key=lambda v:(-sum(abs(homes(v)-homes(w)) <= 1 for w in row), v))
            for v in row:
                unsafe[abs(v)] += int(abs(homes(v)-homes(anchor)) > 1)
            if j//5 not in marked or j%5 != 2:
                assert all(abs(homes(v)-homes(anchor)) <= 1 for v in row)
        tau = F(len(marked), records)
        priced = sum(25-(5-b)**2-b for b in unsafe.values())
        assert set(unsafe.values()) <= {0,1}
        assert F(priced,25*3*cores) == F(16 if three_homes else 8,15)*tau
        for b in range(6):
            counted = sum((i < b or j < b) and i != j for i,j in product(range(5),repeat=2))
            assert counted == 25-(5-b)**2-b <= 8*b
        total += 25*3*cores
    print("Raw two- and three-home ordered comparisons at their charged coefficient", total, flush=True)


def local_costs(frame, word, pivot_gauge):
    result = []
    for flip in (0,1):
        paid = [0,0]
        for j, (a, b) in enumerate(zip(frame[::2], frame[1::2])):
            if word[abs(a)] ^ flip == int(a < 0) and word[abs(b)] ^ flip == int(b < 0):
                paid[int(j >= 15)^pivot_gauge] += 1
        result.append(min(paid))
    return tuple(result)


def omissions():
    primary = (tuple(range(1,61)), tuple(range(61,121)))
    base = connect_and_complement(primary, 1, complete_connectors=True)
    raw = ordinary_rows(tuple(enumerate(base)))
    stars = {abs(raw[j][0]): raw[j:j+30] for j in range(0,len(raw),30)}
    coords = {i:(i,0) for i in range(1,181)}
    counts = bank_counts(stars, coords, True)
    edges = {tuple(sorted((abs(a),abs(b)))) for _, a, b in raw}
    blocks = PairBlocks(edges)
    assert Counter(map(len, blocks.sites)) == {2:60, 3:30}
    native = set()
    for x, first in ((1,121),(61,151)):
        side = [x,*range(first,first+30)]
        native.update(tuple(side[j:j+3]) for j in range(0,29,2))
    assert native == {s for s in blocks.sites if len(s) == 3}
    link_mass = 0
    for scope, weights in counts.items():
        outer, _ = blocks.project(scope)
        sizes = {len(blocks.sites[i]) for i in outer}
        assert len(sizes) == 1
        if sizes == {3}:
            assert len(outer) == 2
            link_mass += sum(weights.values())
    assert link_mass == 2*31**2*225
    fit = fit_bundle_quartets(counts, edges, 1)
    assert fit.settled_weight == 225*len(base) and fit.measured_loss == 0 and not fit.part_bits
    rng = Random(90189)
    raw_word = {i:rng.getrandbits(1) for i in coords}
    phase = {i:rng.getrandbits(1) for i in coords}
    physical = {i:b^phase[i] for i,b in raw_word.items()}
    for j in range(0,len(base),2):
        framed = [tuple(-lit if phase[abs(lit)] else lit for lit in base[h]) for h in (j,j+1)]
        a, b = (local_costs(frame, physical, rng.getrandbits(1)) for frame in framed)
        assert a == tuple(reversed(b)) and a == local_costs(base[j], raw_word, 0)
    print("Omission two-bit blocks, signed link marks, gauge-transported complementary frames",
          len(native), link_mass, len(base), flush=True)


def printed_rows(raw, decorated):
    rows = [c for block in print_native(raw,decorated)[2] for c in block]
    Random(2607).shuffle(rows)
    return rows


def validate_words(printed, words, costs):
    names = {abs(lit) for row in printed for lit in row}
    for word, cost in zip(words, costs, strict=True):
        assert word.keys() == names and set(word.values()) <= {0,1}
        assert sum(all(word[abs(lit)] == int(lit < 0) for lit in row) for row in printed) == cost


def switched_fixture():
    base = tuple(f for f, n in path_inventory(2,3,seed=7411,opposed=True) for _ in range(n))
    lift = SocketLift(base, 32, 64, Random(2607), by_sign=True)
    initial = tuple(lift.materialize())
    swaps = 0
    for ports in lift.groups.values():
        pair = next(((a,b) for a,b in combinations(ports,2) if a[0] != b[0] and lift.edge(a)[1] != lift.edge(b)[1]), None)
        if pair:
            lift.swap(*pair)
            swaps += 1
        if swaps == 48:
            break
    final = tuple(lift.materialize())
    assert swaps == 48 and final != initial
    return ordinary_rows(final)


def selection_contrast(printed):
    source, decorated = record_from_native(printed)
    raw = source.rows
    stars = {abs(raw[j][0]):raw[j:j+30] for j in range(0,len(raw),30)}
    names = sorted({abs(lit) for _, a, b in raw for lit in (a,b)})
    identity = {abs(lit):abs(lit) for row in printed for lit in row}
    scores = {}
    def complete(exterior):
        result = [complete_literal_word(printed, raw, decorated, identity, stars,
                                       {v: b^flip for v,b in exterior.items()}) for flip in (0,1)]
        words, costs = zip(*result, strict=True)
        validate_words(printed, words, costs)
        return costs
    for length, q in full_block_quotients(source, (1, 32)):
        coords = q.coordinates
        phase = first_occurrence_frame(stars, coords)
        sites = sorted({coords[n][0] for n in names})
        rng = Random(10 if length == 32 else 4746)
        values = {s:rng.getrandbits(1) for s in sites}
        scores[length] = complete({n:values[coords[n][0]]^coords[n][1]^phase[coords[n][0]] for n in names})
        if length == 1:
            assert len(sites) == len(names)
            rng = Random(2392)
            boundary = complete({v:rng.getrandbits(1) for v in names})
            assert boundary == (1031,1080)
    assert scores == {1:(1021,1085),32:(1056,1056)}
    assert sum(scores[1]) < sum(boundary) < sum(scores[32])
    assert max(scores[32]) < 1080 == max(boundary) < max(scores[1])
    print("Switched native selection", len(printed), scores, boundary, flush=True)


def blind_returns():
    cases = []
    for side, spacing, subset in ((1,64,(0,1)), (3,3,(32,33,34,12,30))):
        src = exchanged_source(side, spacing, old_gauge=301)
        cases.append(numbered_rows(exchange_inventory(src, subset=subset, heavy=3), 4))
    cases.append(switched_fixture())
    expected = {
        80: ((2,120,17040,(4,4)), (2,120,18000,(0,0))),
        232: ((2,120,50160,(0,0)), (2,120,50160,(0,0))),
        384: ((32,960,81600,(0,0)), (32,960,81600,(0,0))),
    }
    for raw in cases:
        for decorated in (False,True):
            printed = printed_rows(raw, decorated)
            if raw is cases[-1]:
                selection_contrast(printed)
            previous = None
            for include in (False,True):
                fit = numbered_bundle_pair(printed, include_previous=include)
                validate_words(printed, fit.words, fit.costs)
                assert (fit.block_length, fit.measured_errors, fit.charged_deletion,
                        fit.costs) == expected[len(raw)//30][int(include)]
                if include:
                    assert max(fit.costs) <= previous
                previous = max(fit.costs)
                print("Clause-only reader", len(raw)//30, len(printed), include, fit.method, fit.block_length,
                      fit.measured_errors, fit.charged_deletion, fit.costs, flush=True)


if __name__ == "__main__":
    coordinates()
    weights_and_caps()
    two_draw_anchors()
    omissions()
    blind_returns()
