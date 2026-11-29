"""Verify the thermal list on literal prints, noisy inventory, and genuine SAT queries."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint
from check_matching_energy_queries_on_sibling_restrictions import sat, satisfies
from check_recover_old_clauses_from_robust_reprints import print_rows
from check_three_gibbs_levels_on_adjacent_sat_restrictions import (
    CORNERS, PERFECT, check_literal_block, finite_gap_compiler, small_satisfiable, weighted_min,
)
from native_reprint_of_robust_matching_losses import reprinted_clauses
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from three_estimates_for_the_registered_gibbs_mean import (
    ACCURACY, BIAS, EDIT_RADIUS, FAR, LINEAR, SLOPE, TAIL, THERMAL, anonymous_clean_mean_list,
    block_size_from_order, entropy_charge, mean_list, microscopic_sat_queries, numbered_group_counts,
    numbered_mean_list, walsh_loss, SIBLING_BITS, SIBLING_SHARES, unpromised_sibling_query,
)
from three_gibbs_levels_on_adjacent_sat_restrictions import (
    MAX_DECORATED_ROWS_PER_OLD, combine_gap_sources, energy_interval, printed_restriction, scaled_share_band,
)


def inequalities():
    alpha, beta = SLOPE**2 / (2 + SLOPE), 4 / (2 + SLOPE)
    charge = 6 + alpha*(F(2, 3) + BIAS**3/16 + LINEAR/8) + beta*(F(2, 3) + F(3, 512)) + 3*THERMAL/16
    assert charge < F(15, 2)
    assert 0 < SLOPE < 2 and F(1,4) + F(5,8)*SLOPE + 3*THERMAL/16 + F(13,3) < 6
    assert 3992000*TAIL < F(1, 1 << 54)
    for j in range(4):
        assert BIAS**(3-j) * (1-BIAS)**j <= BIAS**3 + j*LINEAR
    slack = {}
    for block, p in product((19, 25), (0, 3)):
        density = 16 * block * (2276 + 1216*p)
        slack[block, p] = ((2*ACCURACY - F(15,2)*EDIT_RADIUS)*density
                           - alpha*(BIAS**3 + LINEAR*p) + beta*FAR - 3*THERMAL - F(1, 1 << 54))
        assert slack[block, p] > F(1, 3000)
        assert (2*ACCURACY - F(7)*EDIT_RADIUS)*density > THERMAL + F(1, 1 << 54)
    assert (F(5,8) + F(3,1024))*EDIT_RADIUS*3992000 < FAR/2
    return {key: float(value) for key, value in slack.items()}, float(charge)


def loss_rank():
    rng = Random(51719)
    families = [tuple(row for j, row in enumerate(CORNERS) if mask >> j & 1) for mask in range(1, 256)]
    families.extend(CORNERS*4 + extra for extra in tuple(families))
    for _ in range(160):
        pool = [tuple(v if rng.randrange(2) else -v for v in rng.sample(range(1, 7), 3))
                for _ in range(rng.randrange(3, 19))]
        families.append(tuple(rng.choice(pool) for _ in range(36)))
    comparisons = far = 0
    for clauses in families:
        names = sorted({abs(v) for c in clauses for v in c})
        coeff = walsh_loss(clauses)
        values = []
        for w in range(1 << len(names)):
            by_name = {v: w >> j & 1 for j, v in enumerate(names)}
            actual = sum(not any(by_name[abs(v)] == (v > 0) for v in c) for c in clauses)
            assert 8 * actual == len(clauses) + sum(s * (-1)**((a & w).bit_count()) for a, s in coeff.items())
            values.append(actual)
            comparisons += 1
        v = min(values)
        rank = 0
        basis = {0}
        for a in coeff:
            if a not in basis:
                basis |= {x ^ a for x in basis}
                rank += 1
        assert len(names) - rank >= 0 and values.count(v) >= 1 << (len(names)-rank)
        assert rank <= 3*(len(clauses)-8*v)
        if v >= FAR*len(clauses):
            assert entropy_charge(clauses, v) <= 3*len(clauses) - F(65*v,3)
            far += 1
    return len(families), comparisons, far


def counter_queries():
    checked = 0
    for original in ((), CORNERS[:1], CORNERS[2:5], CORNERS, PERFECT, CORNERS[:3]*3):
        n = len(original)
        for threshold in range(-1, n+2):
            other = min(n+1, threshold+2)
            questions = microscopic_sat_queries(original, (threshold, other))
            for bits in product((0, 1), repeat=3):
                loss = sum(not satisfies((c,), bits) for c in original)
                pins = tuple((v if b else -v,) for v, b in enumerate(bits, 1))
                for query, bound in zip(questions, (threshold, other)):
                    assert sat(query + pins) == (loss <= bound)
                    checked += 1
    return checked


def numbered_and_anonymous():
    old = ((-1, -2, -3),)
    lift = RobustMatchingLift(old, 13)
    totals = []
    for decorated in (False, True):
        native = IndexedNativePrint(old, decorated)
        width = native.block_size
        assert block_size_from_order(native.rows, native.row) == width
        # Coprime candidate block lengths on the very same stream length.
        packet = tuple(native.row(j) for j in range(width))
        for corrupt in (0, 1):
            def repeated(j):
                return (7, 8, 9) if corrupt and j == width else packet[j % width]
            assert block_size_from_order(16*19*25, repeated) == width
        actual = numbered_mean_list(native.rows, native.row, width=width)
        target = mean_list(native.rows, len(native.invert), 0)
        assert actual == target and target.select((1, 1)) == target.estimates[0]
        received = print_rows(reprinted_clauses(lift), 2*lift.fibers, decorated, seed=5, unsigned=True)
        assert anonymous_clean_mean_list(received) == target
        totals.append(native.rows)
    return totals


def numbered_gate_inventories():
    addresses = 0
    for old, decorated in product(CORNERS, (False,True)):
        native = IndexedNativePrint((old,), decorated)
        counted = [0, 0]
        for gate in range(len(native.invert)):
            for group in range(124*gate+120, 124*gate+124):
                a,b = numbered_group_counts(group,native.block_size,native.row)
                counted[0] += a
                counted[1] += b
                addresses += 48
        for group in (0, 119, 124*len(native.invert), native.groups-1):
            assert numbered_group_counts(group,native.block_size,native.row) == (0,0)
            addresses += 48
        assert counted == [16*len(native.invert), 8*sum(literal > 0 for literal in old)]
    return addresses


def large_damaged_prints():
    rng = Random(63841)
    groups = rows_checked = endpoints = tcount = 0
    for broad, narrow in ((PERFECT, PERFECT), (PERFECT, CORNERS), (CORNERS, CORNERS)):
        layout = combine_gap_sources(broad*8, narrow*8)
        v = weighted_min(layout.weighted)
        pos = layout.gates - 2*layout.old_rows
        for decorated in (False, True):
            native = layout.printing(decorated)
            n, width = native.rows, native.block_size
            d = n >> 32
            assert d >= 2
            edits = {}
            affected = set()
            for i in range(d):
                g = rng.choice((rng.randrange(native.groups), 124*rng.randrange(layout.gates)+120))
                # Each replacement changes precisely one counted literal sign.
                at = (16*g + rng.randrange(16))*width + rng.randrange(3)*(5 + 2*decorated)
                x, y, z = native.row(at)
                edits[at] = (x, y, -z)
                affected.add(g)
            def read(at):
                return edits[at] if at in edits else native.row(at)
            dg = dp = 0
            for g in sorted(affected):
                real = numbered_group_counts(g, width, native.row)
                changed = numbered_group_counts(g, width, read)
                dg += changed[0] - real[0]
                dp += changed[1] - real[1]
                groups += 1
                rows_checked += 96
            assert abs(dg)+abs(dp) <= len(edits)
            menu = mean_list(n, layout.gates + F(dg,16), pos + F(dp,8), d)
            minimum = 4*layout.gates + 2*v
            lo, coarse_hi = energy_interval(layout, v, decorated)
            # Count actual old minimizers for an independent upper endpoint on this fixture.
            names = max(abs(a) for row, _ in layout.weighted for a in row)
            patterns = [tuple(w >> j & 1 for j in range(names)) for w in range(1 << names)]
            minimizers = sum(sum(count for row, count in layout.weighted if not satisfies((row,), bits)) == v
                             for bits in patterns)
            charge = names - (minimizers.bit_length()-1) + F(7*v,3)
            hi = min(coarse_hi, lo + 2*charge/(497*n) + F(1,4*width*(1 << 123)) + F(8192,1 << 256))
            clean = mean_list(n, layout.gates, pos)
            result = clean.select(tuple(minimum <= k for k in clean.thresholds))
            assert all(abs(result-m) < ACCURACY for m in (lo, hi))
            # Price every allowed received optimum and both outer thermal endpoints.
            strong = 3*layout.old_rows - F(65*v, 3) if v else layout.old_rows
            upper = minimum + THERMAL*strong + F(13*d,3) + TAIL*n
            for loss in range(minimum-d, minimum+d+1):
                value = menu.select(tuple(loss <= t for t in menu.thresholds))
                assert abs(F(loss,n)-value) < ACCURACY and abs(upper/n-value) < ACCURACY
                endpoints += 2
            tcount += 1
    return tcount, groups, rows_checked, endpoints


def four_sibling_levels():
    least = F(1)
    cuts = [F(i+j,1024) for i,j in zip(SIBLING_SHARES, SIBLING_SHARES[1:])]
    for edit in (0, EDIT_RADIUS):
        bands = [scaled_share_band(F(j,128),1+F(1,256),MAX_DECORATED_ROWS_PER_OLD,ACCURACY,edit)
                 for j in SIBLING_SHARES]
        least = min(least, *(min(t-lo[1], hi[0]-t) for t,lo,hi in zip(cuts, bands, bands[1:])))
        intrinsic = [scaled_share_band(F(j,128),1+F(1,256),MAX_DECORATED_ROWS_PER_OLD,0,edit)
                     for j in SIBLING_SHARES]
        assert max(hi-lo for lo,hi in intrinsic) < F(101,10000) < 2*ACCURACY*16*19*2276
    assert least > F(3, 400)
    seen = set()
    words = endpoints = literal = 0
    for mask in range(1,256):
        rows = tuple(c for j,c in enumerate(CORNERS) if mask >> j & 1)
        for b in ((),(0,),(1,)):
            truth = tuple(int(small_satisfiable(printed_restriction(rows,3,b+(x,)))) for x in (0,1))
            layout = unpromised_sibling_query(rows,3,b,finite_gap_compiler)
            symbol = SIBLING_BITS.index(truth)
            value = weighted_min(layout.weighted)
            assert value == SIBLING_SHARES[symbol]
            if symbol in (1,2):
                assert 0 < value < FAR*layout.old_rows
            for decorated in (False,True):
                lo,hi = energy_interval(layout,value,decorated)
                assert layout.symbol(lo-ACCURACY,decorated) == layout.symbol(hi+ACCURACY,decorated) == symbol
                estimate = layout.estimates(decorated)[symbol]
                assert max(abs(estimate-lo), abs(estimate-hi)) < ACCURACY
                endpoints += 2
                if (truth,decorated) not in seen:
                    native = layout.printing(decorated)
                    blocks = native.rows//native.block_size
                    for j in (0, 1, 15, blocks//2, blocks-1):
                        literal += check_literal_block(native,j)
                    seen.add((truth,decorated))
            words += 1
    assert len(seen) == 8
    return words, endpoints, literal, float(least)


if __name__ == "__main__":
    print("Certified affine endpoint slacks and total inventory-error charge", inequalities())
    print("Signed formulas, literal Walsh losses and far entropy cases", loss_rank())
    print("CNF threshold projections", counter_queries())
    print("Full reordered anonymous and canonical numbered source sizes", numbered_and_anonymous())
    print("Microscopic signed entries recovering the two counts on all old corners", numbered_gate_inventories())
    print("Large edited printers, recounted groups, inspected rows and quantified endpoints", large_damaged_prints())
    print("Sibling truth pairs, thermal endpoints, literal clauses and four-band slack", four_sibling_levels())
