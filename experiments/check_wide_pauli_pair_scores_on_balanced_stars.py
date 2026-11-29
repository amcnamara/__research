"""Check balanced Pauli pairs, their quartic trace and the original regular-lift rate."""

from fractions import Fraction as F
from itertools import product
from random import Random

import numpy as np

from exact_exterior_sign_balance_on_the_complete_pivot_reduction import fair_loss_mass, joint_terms
from pauli_pair_scores_on_balanced_stars import (
    COST_TILT, COUNT_TILT, bernstein, conditional_score, degree_rate, even_score_coefficients,
    native_lower, squared_bias_bound,
)
from rounding_named_pauli_clause_measurements import multiply, symplectic, y_count


def exact_axes(k):
    d = 1 << k
    result = []
    for x,z in product(range(d),repeat=2):
        axis = np.zeros((d,d),dtype=complex)
        for i in range(d):
            axis[i^x,i] = (1j**y_count(x*d+z,k)) * (-1)**((z&i).bit_count()%2)
        result.append(axis)
    return result


def pair_samples(k,q):
    return [(a,a^q,(-1)**(multiply(a,a^q,k)//2)) for a in range(4**k)
            if not symplectic(a,q,k)]


def operator_trace():
    rng = Random(338631)
    comparisons = 0
    for k,reps in ((1,16),(2,24),(3,16),(4,4)):
        axes = exact_axes(k)
        d = 1 << k
        pairs = [pair_samples(k,q) for q in range(d*d)]
        for _ in range(reps):
            a,b = [[rng.randrange(-3,4) for _ in axes] for _ in range(2)]
            left,right = [sum(w*v for w,v in zip(values,axes)) for values in (a,b)]
            hermitian = (left@right+right@left)/2
            coefs = []
            for q,edges in enumerate(pairs):
                coef = sum(a[i]*b[j]*sign for i,j,sign in edges)
                assert np.trace(axes[q]@hermitian) == d*coef
                coefs.append(coef)
            assert d*sum(v*v for v in coefs)==np.trace(hermitian@hermitian)
            assert sum(v*v for v in coefs)<=d*sum(v*v for v in a)*sum(v*v for v in b)
            squared = sum(F(c,len(e))**2 for c,e in zip(coefs,pairs))/(d*d*3**4)
            assert squared<=squared_bias_bound(k)
            comparisons += len(pairs)
    return comparisons


def one_row_per_bank():
    # At one row per bank the optimized pivot loses once exactly if both exterior pairs are false.
    rng = Random(498)
    checked = observations = 0
    for k in (1,2):
        n = 4**k
        tables = (product(range(1<<n),repeat=2) if k==1 else
                  [(rng.randrange(1<<n),rng.randrange(1<<n)) for _ in range(40)])
        for left,right in tables:
            for q in range(n):
                edges = pair_samples(k,q)
                t = F(sum(sign*(-1)**(((left>>a)^(right>>b))&1) for a,b,sign in edges),len(edges))
                critical = []
                for sigma in (0,1):
                    count = 0
                    for a,b,sign in edges:
                        for first in (0,1):
                            second = first^1^sigma^(sign<0)
                            count += (left>>a)&1 == first and (right>>b)&1 == second
                            observations += 1
                    critical.append(F(count,2*len(edges)))
                assert critical==[(1-t)/4,(1+t)/4]
                assert critical[0]*critical[1]/2==conditional_score(1,t)
                checked += 1
    return checked,observations


def score_price():
    prices = []
    check_points = 0
    for tilted in (False,True):
        p = even_score_coefficients(15,tilted=tilted)
        for j in range(-38,39):
            t = F(j,39)
            assert sum(c*t**(2*i) for i,c in enumerate(p))==conditional_score(15,t,tilted=tilted)
            check_points += 1
        if tilted:
            assert p[0]==sum(w for w,_,_ in joint_terms(COST_TILT,COUNT_TILT))
            bounds = bernstein(p[1:])
            assert 0<min(bounds) and bounds[0]==max(bounds)<F(23235,10**6)
        else:
            assert p[0]==sum(i*v for i,v in enumerate(fair_loss_mass(15)))/30
            bounds = bernstein([-v for v in p[1:]])
            assert 0<min(bounds) and bounds[0]==max(bounds)<F(15548,10**5)
        prices.append((p[0],bounds[0]))
    mu,native = prices[0]
    baseline,tilt = prices[1]
    lower = native_lower(12,1<<40,mu,native)
    rate = degree_rate(35,1<<60,baseline,tilt)
    assert lower>F(3,32)+F(2,10**6)
    assert rate>F(22,10**13)
    assert native_lower(11,1<<40,mu,native)<F(3,32)
    assert degree_rate(34,1<<60,baseline,tilt)<0
    return check_points,float(native),float(tilt),float(lower),float(rate)


if __name__=="__main__":
    print("Literal Hermitian coefficient identities",operator_trace())
    print("Complete one-pair stars and literal observations",one_row_per_bank())
    print("Exact score evaluations, two curvature constants, 12-qubit loss and 35-qubit rate",score_price())
