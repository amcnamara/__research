"""Exact socket bounds and original-clause tests for two words with complementary exteriors."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_numbering_and_sibling_pairs_on_both_native_sat_printers import fallback_row
from check_opposite_pivot_words_on_balanced_pooled_stars import raw_checks
from check_public_left_labels_on_the_genuine_folded_sat_image import literal_trace
from check_rational_partition_on_a_new_numbered_sat_packet import shuffled_print
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    DEGREE, REPAIR, balanced_fallback, log_bounds,
)
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from minimum_shared_pivots_for_two_received_sat_words import (
    feasible_choices, lower_count, minimum_shared_native_pair, options, paired_choices,
    pivot_prices, summed_prices,
)
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift


def compute_bounds():
    ideal = F(24285, 4096)
    slope = (1-F(6435, 65536))/2
    for k in range(31):
        expectation = sum(F(comb(k, j)*min(j, k-j), 2**k) for j in range(k+1))
        assert expectation >= ideal + slope*(k-15)
        if k == 15:
            assert expectation == ideal

    cells = 0
    for a, b in product(range(16), repeat=2):
        for i, j in product(range(a+1), range(b+1)):
            table = ((i, a-i), (j, b-j))
            base, gains = summed_prices((table,))
            d = abs(2*(i-j)-a+b)
            assert base == [(a+b-d)//2]
            assert gains == [max(0, (abs(a-b)-d)//2)] and gains[0] <= 7
            assert max(sum(table[p]) for p in (0,1)) <= 15
            cells += 1

    e = F(1, 2**25)
    law = 6*e
    edit = 30*(1+e)*law
    hist = edit + e
    bias = F(61, 59)*(4*e+2*law) + 3*e
    price_error = 15*slope*bias + edit + 15*e
    assert price_error < F(11, 10**6)
    pointwise = (ideal-price_error-F(45,8))/7
    physical = (ideal-price_error-F(14,1000)-4*REPAIR-F(45,8))/7
    exponent = F(14,1000)**2/15 - 60*F(694,1000)/DEGREE - F(501,10**14)
    assert pointwise > F(4342,10**5) and physical > F(414,10000)
    assert exponent > F(14,10**7)
    honest_upper = (ideal+edit+15*e-F(45,8))/7
    clean_zeros = F(1,2**14)
    exceptional = F(30,2**50)
    perfect_common = 1-clean_zeros-hist-exceptional
    peak = F(comb(15,7), 2**14)*(1-exceptional)-hist
    assert honest_upper < F(4343,10**5) and peak > F(39,100)
    assert perfect_common > F(99993,10**5)
    # A coherent perfect exterior, regardless of its provenance, has positive counts
    # on both banks at no more than 4*hist of its stars.
    unusual = 15*bias + 17*4*hist
    assert 1-clean_zeros-hist-unusual > F(9995,10000)
    # Whole-star complementation symmetrizes i with 15-i, leaving their minimum unchanged.
    def mean_opposite(p):
        return sum(comb(15,i)*p**i*(1-p)**(15-i)*min(i,15-i) for i in range(16))
    assert mean_opposite(F(1,2)) == ideal
    assert mean_opposite(F(5,8)) == F(5807634401025,1099511627776) < F(45,8)
    return cells, price_error, pointwise, physical, honest_upper, perfect_common


def perfect_word_tilt():
    tilt, penalty, p15 = F(19,10), F(1,100), F(1,2**14)
    for a,b in product(range(16),repeat=2):
        k = a+b
        free = min(1,F(2,2**k))
        bad = (1-F(1,2**a))*(1-F(1,2**b))
        ideal = 1+(tilt-1)*free-(1-penalty)*bad
        assert ideal <= 1+(tilt-1)*(p15+F(15-k,14))
    e = F(1,2**25)
    hist = 30*(1+e)*6*e+e
    bias = F(61,59)*16*e+3*e
    excess = (tilt-1)*(p15+15*bias/14)+tilt*hist
    assert excess/(tilt-1) < F(74,10**6)
    rate = (log_bounds(tilt)[0]/8000 - excess - 60*F(694,1000)/DEGREE
            - F(501,10**14) - 4*REPAIR*6)
    assert log_bounds(tilt/penalty,terms=300)[1] < 6 and rate > F(28,10**7)
    return float(excess), float(rate)


def exact_sockets():
    # Four independently shuffled sign pools, each with one true out of two ports.
    # Each of the two signs of a type has the same selected-clone fraction.
    shape = ((0,1), (0,3), (2,1), (2,3))
    values = []
    for bits in product((0,1), repeat=8):
        cost = 0
        for star,(u,v) in enumerate(shape):
            a, b = bits[2*u+int(star%2)], bits[2*v+int(star>=2)]
            a ^= int(u == 2)
            b ^= int(v == 3)
            # In the negative bank one fixed true pair opposes this positive row.
            # Its other 28 pairs are always opposed.
            first = ((int(a == b == 0),int(a == b == 1)),(0,1))
            cost += summed_prices((first,))[0][0]
        values.append((bits,cost))
    conditioned = [c for bits,c in values if all(bits[2*i]+bits[2*i+1] == 1 for i in range(4))]
    placements = []
    for where in product((0,1), repeat=4):
        key = tuple(int(j == where[i]) for i in range(4) for j in range(2))
        placements.append(dict(values)[key])
    assert Counter(conditioned) == Counter(placements) and len(placements) == 16
    # The projection of a fixed number of labelled socket ones has exactly this law.
    assert F(len(conditioned),len(values)) == F(1,16)
    assert len(set(placements)) > 1
    return sorted(Counter(conditioned).items())


def compare_small_frontiers():
    rng = Random(19307)
    trials = 0
    for _ in range(40):
        prices = [tuple((a, 15-a) for a in (rng.randrange(16), rng.randrange(16)))
                  for j in range(4)]
        outcomes = []
        for assignments in product(*(options(t) for t in prices)):
            outcomes.append(tuple(sum(t[d] for t in assignments) for d in range(3)))
        for limits in ((16,32),(24,20),(27,27),(40,25)):
            eligible = [h for a,b,h in outcomes if a<=limits[0] and b<=limits[1]]
            result = feasible_choices(prices, limits, 4)
            assert (None if result is None else sum(p == q for p,q in result)) == min(eligible,default=None)
            trials += 1
        mirrored = [t for table in prices for t in (table, tuple((b,a) for a,b in reversed(table)))]
        opposite, gains = summed_prices(mirrored)
        for cap in range(0,9,2):
            bits = paired_choices(mirrored,cap)
            total = tuple(sum(t[pair[d]][d] for t,pair in zip(mirrored,bits)) for d in range(2))
            assert total[0] == total[1]
            assert sum(total) == sum(opposite)-sum(sorted(gains,reverse=True)[:cap])
    for menus,k,minimum in (([((0,0),(2,2))]*2,1,2),
                            ([((7,7),(6,6))]*2+[((4,5),(0,1)),((5,4),(1,0))],17,1)):
        assert lower_count(*summed_prices(menus),2*k) == 1
        selected = feasible_choices(menus,(k,k),4)
        assert sum(p==q for p,q in selected) == minimum
    return trials


def trace_frames(seed):
    rows, _, _, _ = literal_trace(seed,96,False)
    frames = []
    for start in range(0,len(rows),30):
        frame = tuple((1 if lit > 0 else -1)*(abs(lit)-96)
                      for row in rows[start:start+30] for lit in row[1:])
        frames.extend((frame, tuple(-v for v in frame)))
    return frames


def literal_runs(rows, exterior_rule=None, *, limits=None):
    results = []
    for decorated in (False,True):
        printed = shuffled_print(rows,decorated)
        received, _ = record_from_native(printed)
        exterior = None if exterior_rule is None else {
            abs(v): exterior_rule(abs(v)) for row in received.rows for v in row[1:]}
        returned = minimum_shared_native_pair(printed,exterior,limits=limits)
        raw_checks(printed,returned.words,returned.costs)
        left, right = returned.words
        shared = sum(left[s.pivot] == right[s.pivot] for s in received.stars)
        used = returned.minimum
        assert used is None or shared == used
        assert all(left[abs(v)] != right[abs(v)] for row in received.rows for v in row[1:])
        results.append((len(printed), returned.opposite_sum, returned.sum_lower, used,
                        returned.costs,returned.paired))
    assert results[0][1:] == results[1][1:]
    return results


def retained_rows():
    # The zero exterior is a rule on received IDs. Discard both producer dictators.
    result = {}
    for seed, expected in ((33408,(1162,None,None,(549,549))),
                           (33409,(1058,0,0,(529,529))),(33412,(1138,38,38,(539,539)))):
        frames = trace_frames(seed)
        pair = literal_runs(ordinary_rows(tuple(enumerate(frames))))
        assert pair[0][1:5] == expected
        result[seed] = pair
    # The same genuine selected rows now get actual fixed-count signed socket assignments.
    lift = SocketLift(trace_frames(33412),2,2,Random(88271),by_sign=True)
    rows = ordinary_rows(tuple(lift.materialize()))
    def received_bit(v):
        return int(v%83==0)
    result["two-clone"] = literal_runs(rows,received_bit)
    assert any(len({received_bit(v) for v in cloud})>1 for cloud in lift.clouds.values())
    assert result["two-clone"][0][1:] == (2278,67,67,(1079,1079),False)
    return result


def asymmetric_native():
    frame = tuple(v for j in range(30) for v in
                  ((2*j+1,2*j+2) if j<5 else (-(2*j+1),-(2*j+2)) if j<15
                   else (2*j+1,-(2*j+2))))
    output = []
    for frames in ((frame,)*32, (frame,tuple(-v for v in frame))*16):
        result = literal_runs(ordinary_rows(tuple(enumerate(frames))))
        output.append(result)
    assert output[0][0][1:4] == (160,0,7) and output[0][0][4] == (85,80)
    assert output[1][0][1:5] == (160,0,0,(80,80))
    return output


def fixed_fallback():
    rows = tuple(balanced_fallback(60))
    result = literal_runs(rows,limits=(0,0))
    assert result[0][1:5] == (0,0,0,(0,0))
    # Spot-check representative full-degree blocks using the literal address formula.
    for t,h in product((0,1,DEGREE-2,DEGREE-1),(0,30,DEGREE-30)):
        star = [fallback_row(DEGREE,t*DEGREE+h+j) for j in range(30)]
        zeros = {abs(v): 0 for row in star for v in row[1:]}
        price = pivot_prices(star,zeros)
        assert summed_prices((price,))[0] == [0]
    return result


if __name__ == "__main__":
    print("Cells, socket error, coherent/physical lower bounds, honest upper and perfect fraction:",
          compute_bounds(), flush=True)
    print("Perfect-word signed-pool tilt error and certified rate:", perfect_word_tilt(), flush=True)
    print("Exact signed pool costs and finite two-budget checks:", exact_sockets(), compare_small_frontiers(), flush=True)
    print("Received asymmetric table and its conjugate:", asymmetric_native(), flush=True)
    print("Fixed fallback and original-degree address checks:", fixed_fallback(), flush=True)
    print("Retained folded charts, both native formats and signed two-clone return:", retained_rows())
