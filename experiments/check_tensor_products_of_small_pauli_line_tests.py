"""Price strict local Pauli lines on coupled blocks and check the disguised genuine SAT rows."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
from random import Random

import numpy as np

from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms,check_native_tables
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from check_wide_pauli_pair_scores_on_balanced_stars import exact_axes
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    COST_TILT,COUNT_TILT,DEGREE,PRE_JOIN_FRACTION,fair_loss_mass,joint_terms,log_bounds,
)
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities,verify
from pauli_pair_scores_on_balanced_stars import bernstein,conditional_score,even_score_coefficients
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from rounding_named_pauli_clause_measurements import lines,multiply,ordinary_loss,sign_table,symplectic
from rounding_products_of_contextual_pauli_lines import construct,line_mask,local_mean,local_sign_tables


def check_local_orbits():
    counts = []
    for w in (1,2,3):
        tested = 0
        for a,b in product(range(4**w),repeat=2):
            mask = line_mask(a,b)
            bias = local_mean(w,mask)
            if not a or not b or a==b:
                assert bias == 1
            elif symplectic(a,b,w):
                assert bias == 0
            else:
                assert bias == (-1)**(multiply(a,b,w)//2)*F(3,5)
            tested += 1
        counts.append((w,len(local_sign_tables(w)),tested))
    return counts


def tensor_filters():
    width = 2
    each = 2**width
    n = each**2
    paulis = exact_axes(width)
    grid = {(a,b):np.kron(paulis[a],paulis[b]) for a,b in product(range(1,n),repeat=2)}
    lines_by_pivot = {q:[(a,a^q,multiply(a,a^q,width)//2) for a in range(1,n)
                         if a!=q and not symplectic(a,q,width)] for q in range(1,n)}
    def transpose(m,mask):
        order = [0,1,2,3]
        for j in range(2):
            if mask>>j&1:
                order[j],order[j+2] = order[j+2],order[j]
        return m.reshape([each]*4).transpose(order).reshape((n,n))
    rng = Random(314905)
    checked = 0
    leaked = 0
    for _ in range(5):
        x,y = [{a:rng.randrange(-2,3) for a in grid} for _ in range(2)]
        s,t = [sum(w*grid[a] for a,w in f.items()) for f in (x,y)]
        h = sum(transpose(transpose(s,i)@transpose(t,i),i) for i in range(4))/4
        global_jordan = (s@t+t@s)/2
        assert np.array_equal(h,h.conj().T)
        assert np.sum(abs(h)**2) <= np.sum(abs(s)**2)*np.sum(abs(t)**2)
        for (q,r),p in grid.items():
            literal = sum((-1)**(a+b)*x[i,k]*y[j,l]
                          for i,j,a in lines_by_pivot[q] for k,l,b in lines_by_pivot[r])
            assert np.trace(p@h)==n*literal
            leaked += np.trace(p@global_jordan)!=n*literal
            checked += 1
    assert leaked>0
    return checked,int(leaked)


def price_and_passage():
    score = lru_cache(None)(lambda t:conditional_score(15,t))
    powers = even_score_coefficients(15)
    assert min(bernstein([-j*powers[j] for j in range(1,len(powers))]))>0
    expected = {}
    for width in (2,3):
        table = sign_table(width)
        by_point = defaultdict(list)
        for a,b,c,h in lines(width):
            sign = 1-2*(((table>>a)^(table>>b)^(table>>c)^h)&1)
            for p in (a,b,c):
                by_point[p].append(sign)
        law = Counter(F(sum(x),len(x)) for x in by_point.values())
        expected[width] = []
        for k in range(1,11):
            if width==2:
                assert law == {F(1):6,F(1,3):9}
                observed = sum(F(comb(k,j)*3**j*2**(k-j),5**k)*score(F(1,3**j)) for j in range(k+1))
            else:
                assert law == {F(3,5):63}
                observed = score(F(3,5)**k)
            expected[width].append(observed)
            assert (observed<F(3,32)) == (k <= (8 if width==2 else 6))
    mu = sum(k*p/30 for k,p in enumerate(fair_loss_mass(15)))
    pgf = sum(w for w,_,_ in joint_terms(COST_TILT,COUNT_TILT))
    b = F(14,25)
    price = mu-F(15548,100000)*b**12-F(1,2**54)
    rate = (30*PRE_JOIN_FRACTION*log_bounds(COST_TILT)[0]
            -log_bounds(pgf+F(23235,10**6)*b**39+COUNT_TILT**30*F(1,2**53))[1]
            -60*log_bounds(F(2))[1]/DEGREE)
    assert price > F(3,32)+F(6,10**6) and rate>F(14,10**13)
    return [[float(t) for t in expected[k][-5:]] for k in (2,3)],float(price),float(rate)


def packed(digits,w):
    x = z = 0
    for a in digits:
        x = (x<<w) | (a>>w)
        z = (z<<w) | (a%2**w)
    return (x<<(w*len(digits))) | z


def strict_folded_prints():
    rng = Random(781909)
    old_banks = defaultdict(list)
    for _,i,s,x,y,p,_ in actual_atoms():
        old_banks[i,s].append((x,y,p))
    result = []
    for factors in (2,12,39):
        local_width = 3
        full_width = factors*local_width
        printer = FoldedStarPrint(full_width)
        old = {v:(v-1)&1 for group in old_banks.values() for x,y,_ in group for v in (x,y)}
        exterior = {}
        for i in range(12):
            digits = [rng.randrange(1,64) for _ in range(factors)]
            Q = packed(digits,3)
            old[10000+i%3] = 1
            rows = []
            indices = rng.sample(range(75),60)
            for j in range(30):
                side = int(j>=15)
                x,y,p = rng.choice(old_banks[i%3,side])
                flip = rng.randrange(2)
                left,right = (-1)**flip*x,(-1)**(flip^p)*y
                axes = tuple(rng.choice([a for a in range(1,64) if a!=q and not symplectic(q,a,3)]) for q in digits)
                A = packed(axes,3)
                index = indices[2*j:2*j+2]
                sign = rng.randrange(2)
                rows.append((side,left,right,index,A,sign))
                exterior[A] = tuple(axes)
                exterior[A^Q] = tuple(a^q for a,q in zip(axes,digits))
            exterior[Q] = tuple(digits)
            printer.star(10000+i%3,Q,rng.randrange(2),rows)
        out = printer.clauses
        assert verify(out,full_literal_parities(out),full_width,printer.operators)
        honest = printer.lift_word(old)
        assert ordinary_loss(out,honest)==0
        if factors==2:
            split = {site:(exterior[a],sign) for site,(a,sign) in printer.operators.items()}
            word,price = construct(out,(3,3),split)
            assert price==F(2,25)*len(out)
            hidden = hidden_scores(out,word,24516)
            assert 32*max(loss for _,loss in hidden)<3*len(out)
        else:
            hidden = check_native_tables(out,printer.operators,full_width)
        result.append((factors,len(out),hidden))
    return result


if __name__=="__main__":
    print("Small Clifford/transpose orbits and verified local triples",check_local_orbits())
    print("Partial-transpose product coefficients and ordinary Jordan mismatches",tensor_filters())
    print("Last five repaired reference scores per width, SAT NO price and regular rate",price_and_passage())
    print("Strict local factor counts, folded rows and native outputs",strict_folded_prints())
