"""Check the fixed-shift Gram, its local extremizer and received words from both receivers."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import asin, pi
from random import Random

from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from rounding_fixed_majority_phase_sat_by_signed_pair_correlations import (
    fixed_inequalities, fixed_phase_pass, mixed_price_interval,
)
from rounding_signed_rainbow_sat_without_the_coloring import passing_word
from signed_population_classes_on_robust_row_inputs import loss


ROWS = ((-1,-3,-5), (1,3,6), (1,4,5), (1,4,6), (1,5,-6),
        (-2,3,-4), (-2,-3,-5), (2,3,6), (2,4,5), (2,4,6))


def check_local_prices():
    honest = 0
    for signs in product((1, -1), repeat=3):
        row = tuple(s*i for i,s in enumerate(signs, 1))
        _, tests = fixed_inequalities((row,))
        for phases in product(range(3), repeat=3):
            if len({(c-int(s<0))%3 for c,s in zip(phases,signs)}) != 3:
                continue
            dot = {(i,j): 1 if phases[i]==phases[j] else F(-1,2)
                   for i,j in combinations(range(3),2)}
            assert all(sum(a*dot[i,j] for i,j,a in terms)==bound for terms,bound in tests)
            honest += 1
    assert honest == 48
    low, high = mixed_price_interval()
    assert F(4311802,10**8) < low < high < F(4311803,10**8)
    assert F(3969489,10**8) < low/(1+2*low) < high/(1+2*high) < F(3969490,10**8)
    # Equal direct sum of the two honest signed Gram tables on (+,+,-).
    def signed(c,i,j):
        return (1 if c[i]==c[j] else F(-1,2)) * (-1 if j==2 else 1)
    pair = tuple(sum(signed(c,i,j) for c in ((0,1,0),(0,1,1)))/2
                 for i,j in combinations(range(3),2))
    assert pair == (F(-1,2), F(-1,4), F(-1,4))
    a,b,c = pair
    assert 1+2*a*b*c-a*a-b*b-c*c == F(9,16)
    price = 1/8 + sum(map(asin,pair))/(4*pi)
    assert abs(price-float((low+high)/2)) < 1e-10
    controls=0
    for x,y in product(range(-64,65),repeat=2):
        if x+y<=-32:
            assert asin(x/64)+asin(y/64) <= 2*asin(-.25)+1e-13
            controls+=1
    # Four pairwise-like directions could not all have dot <= -1/2.
    all_triples=tuple(combinations(range(1,5),3))
    _,tests=fixed_inequalities(all_triples)
    assert len(tests)==6 and 4+2*sum(bound for _,bound in tests)==-2
    assert all(0 < sum(v<=2 for v in r) < 3 for r in all_triples)
    print("honest signed local Grams",honest,"cross-pair controls",controls,
          "mixed price",float(low),float(high),"portfolio",float(high/(1+2*high)))


def check_received_words():
    counts=Counter(a for row in ROWS for a in row)
    assert all(counts[v]>counts[-v] and counts[v]+counts[-v]==5 for v in range(1,7))
    phases=(0,0,1,1,2,2)
    assert all(len({(phases[abs(v)-1]-(v<0))%3 for v in row})==3 for row in ROWS)
    assert sorted(loss(ROWS,dict.fromkeys(range(1,7),b)) for b in (0,1))==[2,6]
    renamed=(5,11,74,16,91,83)
    def hide(row):
        return tuple(renamed[abs(x)-1]*(1 if x>0 else -1)*(-1 if abs(x)%3 else 1)
                     for x in reversed(row))
    for rows in (ROWS, tuple(map(hide,reversed(ROWS)))):
        details={}
        fixed=fixed_phase_pass(rows,record=details)
        ordinary=passing_word(rows,coins=Random(1))
        assert details["entry"].startswith("gram") and details["inequalities"]==14
        assert loss(rows,fixed)==loss(rows,ordinary)==0
        print("received",details["entry"],details["gram_steps"],"projection steps")
        for tag,word in (("fixed",fixed),("arbitrary",ordinary)):
            for decorated,clause_count in ((False,190),(True,250)):
                _,n,score,digest=complete_native(rows,word,decorated)
                assert (n,score)==(clause_count,0)
                print(tag,tuple(word[v] for v in sorted(word)),n,score,digest)


if __name__=="__main__":
    check_local_prices()
    check_received_words()
