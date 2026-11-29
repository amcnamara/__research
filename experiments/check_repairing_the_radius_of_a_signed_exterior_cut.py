"""Exact product and shell prices, full derandomized words, and an honest radius obstruction."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from balanced_pivot_degree_reduction import common_price
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from exterior_pair_waves_before_pivot_repair import role_rows
from global_exterior_cuts_on_balanced_pivot_rows import GroupedCycleLift, global_word
from repairing_the_radius_of_a_signed_exterior_cut import (
    cost_by_flips, cut_profiles, product_mean, repaired_printed_word, repaired_word, sphere_mean,
)


def little_shells():
    words = shells = products = 0
    for half in (1,2,3):
        for signed_distances in product(range(3),repeat=2*half):
            counts = [tuple(side.count(j) for j in range(3))
                      for side in (signed_distances[:half],signed_distances[half:])]
            histogram = [0]*(4*half+1)
            for mask in range(1<<(4*half)):
                bad = [0,0]
                for j,d in enumerate(signed_distances):
                    pattern = (0,1,3)[d]
                    if mask >> (2*j) & 3 == pattern:
                        bad[j//half] += 1
                histogram[mask.bit_count()] += min(bad)
                words += 1
            profile = tuple(counts)
            assert tuple(histogram) == cost_by_flips(*profile)
            for j,w in enumerate(histogram):
                assert sphere_mean({profile:1},4*half,j) == F(w,comb(4*half,j))
                shells += 1
            quarter = sum(w*3**(4*half-j) for j,w in enumerate(histogram))
            assert product_mean({profile:1},F(1,4)) == F(quarter,4**(4*half))
            products += 1
    return words,shells,products


def actual_repair(rng):
    lift = GroupedCycleLift(1,1)
    pivots = set(range(1,31))
    reports = []
    native = 0
    for edits in ((),[(p,0) for p in range(1,31,2)]):
        rows,_ = lift.signing("failing",rng,edits)
        starting = global_word(rows,pivots)
        center = {k:v for k,v in starting.word.items() if k not in pivots}
        profiles = cut_profiles(role_rows(rows,pivots),center)
        assert profiles == {((3,8,4),(3,8,4)):30}
        quote = product_mean(profiles,F(1,8))
        assert F(86512,1000000) < quote/900 < F(86513,1000000)
        assert min(starting.costs) == 90 and quote < F(3,32)*len(rows)
        word,spent,price,rate = repaired_word(rows,pivots)
        assert rate == F(1,8) and price == quote and literal_score(rows,word) == spent <= quote
        best_sphere = min((sphere_mean(profiles,60,j),j) for j in range(61))
        reports.append((len(edits),spent,float(quote),best_sphere[1],float(best_sphere[0])))
        for mode in (False,True):
            raw = [r for block in print_native(rows,mode)[2] for r in block]
            received,gauge = transformed(raw,rng)
            w,c,p,q = repaired_printed_word(received,{abs(gauge[v]) for v in pivots})
            assert literal_score(received,w) == c <= p == quote and q in (F(1,8),F(7,8))
            native += len(received)
    return reports,native


def weak_profile():
    lift = GroupedCycleLift(256,1)
    pivots = set(range(1,lift.pivots+1))
    edits = [(p,3) for p in range(1,lift.pivots+1,127)]
    rows,plant = lift.signing("weak",Random(8351),edits)
    true_even = sum(sum(plant[abs(v)]^(v<0) for v in r)%2==0 for r in rows)
    assert not literal_score(rows,plant) and true_even == 2*len(edits)
    base = global_word(rows,pivots)
    assert base.wrong == 115080 and base.costs == (28770,28770)
    center = {v:x for v,x in base.word.items() if v not in pivots}
    profiles = cut_profiles(role_rows(rows,pivots),center)
    expected = Counter()
    for count,side in ((65,(3,8,4)),(65,(4,8,3)),(126,(4,7,4))):
        expected[side,side] = 30*count
    assert profiles == expected
    floor = common_price(15,F(1,4)-F(1,3840))
    assert floor > F(3,32)+F(1,30000)
    for i in range(65):
        q = F(i,64)
        rate = F(1,4)-(1-2*q)**2/3840
        assert product_mean(profiles,q)/len(rows) >= common_price(15,rate) >= floor
    spheres = []
    for total_sites in (60,240,1000,30_000_000):
        for j in (0,1,total_sites//8,total_sites//2,total_sites-1,total_sites):
            value = sphere_mean(profiles,total_sites,j)
            if total_sites<=1000:
                numerator = sum(count*c*comb(total_sites-60,j-k) for (a,b),count in profiles.items()
                                for k,c in enumerate(cost_by_flips(a,b)) if 0 <= j-k <= total_sites-60)
                assert value == F(numerator,comb(total_sites,j))
            assert value/len(rows) >= floor-F(885,total_sites)
            spheres.append(value/len(rows))
    return len(rows),base.wrong,base.costs,true_even,len(profiles),len(spheres),float(floor)


def main():
    print("Direct exterior words, fixed-radius comparisons and product comparisons",little_shells(),flush=True)
    print("Certified centers, derandomized words and received native rows",actual_repair(Random(78456)),flush=True)
    print("Weakly biased clauses, wrong edges, optimal costs, honest errors, profiles, radii and floor",
          weak_profile(),flush=True)


if __name__ == "__main__":
    main()
