"""Read a hidden four-site mark meeting every pivot and score both full microscopic witnesses."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_hidden_even_exterior_marks_on_expanding_pivots import noisy_rows
from check_reading_two_edge_cuts_for_a_near_odd_pivot_word import residual_packing
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE,log_bounds
from hidden_even_exterior_marks_on_expanding_pivots import construct as erase_stars
from shared_quantum_phases import homogeneous_kernel
from solving_outside_even_marked_exterior_rows import construct,construct_printed,fill_marked


def everywhere(rng):
    ordinary,marked,pivots = 116,4,160
    sites,ports = [],[[],[]]
    cursors = [0,ordinary//2]
    for i in range(pivots):
        star = []
        for bank in (0,1):
            star.append(ordinary+1+(i+bank)%marked)
            for _ in range(29):
                ports[bank].append((i,len(star)))
                star.append(1+cursors[bank]%ordinary)
                cursors[bank] += 1
        assert len(set(star))==60
        sites.append(star)
    used = [set(s) for s in sites]
    for pool in ports:
        for _ in range(20*len(pool)):
            (i,j),(k,l) = rng.sample(pool,2)
            x,y = sites[i][j],sites[k][l]
            if i==k or y in used[i] or x in used[k]:
                continue
            used[i].remove(x)
            used[i].add(y)
            used[k].remove(y)
            used[k].add(x)
            sites[i][j],sites[k][l] = y,x
    assert set(Counter((v,j//30) for s in sites for j,v in enumerate(s)).values())=={40}
    return sites,ordinary


def even_code(sites,ordinary):
    tests = [sum(1<<(v-1) for v in s) for s in sites]
    n = max(v for s in sites for v in s)
    basis = homogeneous_kernel(n,tests)
    marker = ((1<<n)-1)^((1<<ordinary)-1)
    assert len(basis)==2
    assert all((marker&m).bit_count()==2 and (m&~marker).bit_count()==58 for m in tests)
    cols = [sum(((m>>j)&1)<<i for i,m in enumerate(tests)) for j in range(n)]
    dual = homogeneous_kernel(len(sites),cols)
    singles = {sum(((w>>i)&1)<<j for j,w in enumerate(dual)) for i in range(len(sites))}
    assert 0 not in singles and len(singles)==len(sites)
    return len(dual)


def local_fills():
    tests = 0
    for signs in product((-1,1),repeat=6):
        rows = [(signs[0]*5,signs[1],2*signs[2]),(6*signs[3],2*signs[4],3*signs[5])]
        for mark in ({1},{1,2},{2},{1,2,3}):
            for bits in product((0,1),repeat=5):
                raw = dict(zip((1,2,3,5,6),bits))
                outs = []
                for assignment in product((0,1),repeat=len(mark)):
                    outs.append(literal_score(rows,raw|dict(zip(sorted(mark),assignment))))
                named = fill_marked(rows,raw,mark)
                assert literal_score(rows,named)*len(outs)<=sum(outs)
                tests += 1
    return tests


def physical():
    rng = Random(25931)
    sites,ordinary = everywhere(rng)
    dual = even_code(sites,ordinary)
    rows,pairs,e,tours = noisy_rows(sites,len(sites),ordinary,rng)
    rank,singles = residual_packing(rows,pairs)
    assert erase_stars(rows) is None
    word,mark,one,two,score = construct(rows)
    assert len(mark)==4 and one==320 and two==0
    assert score==literal_score(rows,word)<=160
    scores = []
    total = 0
    for dec in (False,True):
        _,_,blocks = print_native(rows,dec)
        received,_ = transformed([r for block in blocks for r in block],rng)
        full,n,a,b,v = construct_printed(received)
        assert (n,a,b)==(4,320,0) and literal_score(received,full)==v<=160
        assert set(full)=={abs(x) for r in received for x in r}
        scores.append(v)
        total += len(received)
    return len(rows),dual,tours,e,rank,singles,score,scores,total


def prices():
    p,h = F(1,2**47),F(1,2**59)
    assert F(1,60)-F(2,DEGREE)>F(1,61)
    assert 2*p/60<F(1,2**51)
    assert p/61-h*(1+59*log_bounds(F(2))[1])>20*h
    lam = F(1,10000)
    conductance = 1/(3*(1+DEGREE/(lam*DEGREE-2)))
    assert conductance>F(1,31000)
    # Number of chosen stubs in a candidate small set of ordinary and marked sites has one total.
    small = log_bounds(F(200))[1]+1+DEGREE*(F(501,1000)+F(499,1000)*log_bounds(F(3006,20000))[1])
    assert small<-DEGREE/3
    return float(conductance),float(p/61-h*(1+59*log_bounds(F(2))[1]))


if __name__=="__main__":
    print("Conditional filling controls and asymptotic lower bounds",local_fills(),prices())
    print("Old clauses, dual dimension, Euler tours, inactive exceptions, independent toggles,"
          " single syndromes, three losses, scored microscopic clauses",physical())
