"""Labeled moment matrices, integer crossings, exact squared densities and printed words."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, prod
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from polynomial_tilts_for_independent_clauses import (
    amplitude, below, draw_source, first_passing_degree, leading_determinants,
    loss_weights, minimum_interval, strict_witness,
)


def negative_direction(matrix):
    """Test exact rational PSD by symmetric elimination, including a zero pivot."""
    while matrix:
        pivot = matrix[0][0]
        row = matrix[0][1:]
        if pivot < 0 or (pivot == 0 and any(row)):
            return True
        matrix = [
            [entry-(row[i]*row[j]/pivot if pivot else 0)
             for j, entry in enumerate(old[1:])]
            for i, old in enumerate(matrix[1:])
        ]
    return False


def labeled_controls():
    tests = 0
    for n in range(1, 7):
        for d in range(min(n, 3)+1):
            lo, hi = minimum_interval(n, d, F(1,4096))
            thresholds = (F(-1), F(0), F(3*n,32), F(n,8), lo, hi, hi+F(1,4096))
            masks = [i for i in range(1 << n) if i.bit_count() <= d]
            for cutoff in thresholds:
                values = [(k+F(n-k,8)-cutoff)/8**k for k in range(n+1)]
                matrix = [[values[(a | b).bit_count()] for a in masks] for b in masks]
                assert negative_direction(matrix) == below(n,d,cutoff)
                tests += 1
    return tests


def radial_controls():
    rng = Random(4116)
    checked = 0
    for n in range(1, 9):
        for d in range(n+1):
            coefficients = [rng.randint(-4,4) for _ in range(d+1)]
            coefficients[0] = 3
            weights = [0]*(n+1)
            for word in range(1 << n):
                k = word.bit_count()
                t = [1-8*((word >> i) & 1) for i in range(n)]
                expected = sum(c*sum(prod(s) for s in combinations(t,j))
                               for j,c in enumerate(coefficients))
                assert expected == amplitude(n,k,coefficients)
                weights[k] += 7**(n-k)*expected**2
                checked += 1
            assert tuple(weights) == loss_weights(n,coefficients)
            norm = sum(comb(n,j)*7**j*c*c for j,c in enumerate(coefficients))
            assert sum(weights) == 8**n*norm
    return checked


def cutoff_controls():
    sizes = (32, 256, 1024, 8192, 65536, 524288)
    answers = tuple(first_passing_degree(n) for n in sizes)
    assert answers == (1, 2, 5, 27, 177, 1345)
    assert list(leading_determinants(88,2,4,264)) == [88,0,-112*2*87*88]
    assert not below(88,1,F(3*88,32)) and first_passing_degree(88) == 2
    for n in (*range(1,170),256,1024):
        coefficients = strict_witness(n)
        assert len(coefficients)-1 == first_passing_degree(n)
        weights = loss_weights(n,coefficients)
        assert 32*sum(k*w for k,w in enumerate(weights)) < 3*n*sum(weights)
    return list(zip(sizes,answers))


def probability_and_printed_controls():
    # Multiplication by n-V raises degree by one, for each of 512 powers.
    n = 524288
    assert not below(n,256+512,F(n,10))
    tail = (F(9,10)/F(29,32))**1024
    assert tail < F(1,1000)
    n, d = 1024,32
    weights = loss_weights(n,tuple(25**(d-j) for j in range(d+1)))
    passing = F(sum(w for k,w in enumerate(weights) if 32*k < 3*n),sum(weights))
    assert passing > F(9998,10000)

    count = draws = 0
    rng = Random(12875)
    for n in (4,32,88):
        rows = [(3*i+1,3*i+2,3*i+3) for i in range(n)]
        weights = loss_weights(n,strict_witness(n))
        all_true = (1 << (3*n))-1
        for decorated in (False,True):
            count += realize_source_word(rows,all_true,decorated)
            for _ in range(3):
                word = draw_source(n,weights,rng)
                k = sum(((word >> (3*i)) & 7) == 0 for i in range(n))
                assert weights[k] > 0
                count += realize_source_word(rows,word,decorated)
                draws += 1
    return float(tail), float(passing), draws, count


if __name__ == "__main__":
    print("All labeled monomial matrix comparisons", labeled_controls())
    print("Radial amplitudes from direct labeled words", radial_controls())
    print("Strict crossing degree by clause count", cutoff_controls())
    print("Universal subcritical bound, constructive pass, source draws and printed rows",
          probability_and_printed_controls())
