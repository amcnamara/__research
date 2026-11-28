"""Verify disjoint-copy multiplicities and arbitrary replies in the undecided physical range."""

from fractions import Fraction as Q
from math import ceil

from balanced_native_witnesses_from_seven_windows import balanced_source, extend_word
from counting_witnesses_from_coarse_physical_bits import (
    canonical_input, count_with_comparisons, powered_reference_source, rational_root_of_two, scale_comparison,
)


def passes(word, rows):
    return all(any(((word >> (abs(v)-1)) & 1) != (v<0) for v in row) for row in rows)


def explicit_counts():
    terms = 0
    for n, formula in ((0,[]),(0,[()]),(1,[(1,)]),(1,[(1,),(-1,),(1,1)]),
                       (2,[(1,2),(-1,-2)]),(3,[(1,2,3),(-1,2,3),(2,-2)])):
        count = sum(passes(x,formula) for x in range(1<<n))
        for copies in (1,2):
            for j in {0,1,n*copies+4}:
                declared, rows, switch = powered_reference_source(n, formula, copies, j)
                used = max([switch, *(abs(v) for row in rows for v in row)])
                raw = [0,0]
                for word in range(1<<used):
                    if passes(word,rows):
                        raw[(word>>(switch-1))&1] += 1
                    terms += 1
                assert raw == [1<<j, 16*count**copies]
                assert declared >= used
    return terms


def uncertain_search():
    controls = 0
    for n in range(9):
        for count in range(1+(1<<n)):
            for eps in (Q(1,4),Q(1,7)):
                k = ceil(16/eps)
                value = 16*count**k
                for rule in range(4):
                    calls = []
                    def reported(copies,j):
                        assert copies == k and 0 <= j <= n*k+4
                        calls.append(j)
                        if value >= 8*(1<<j):
                            return True
                        if 8*value <= 1<<j:
                            return False
                        return (False,True,j%2,(j+len(calls))%2)[rule]
                    output = count_with_comparisons(n,eps,reported)
                    assert (1-eps)*count <= output <= (1+eps)*count
                    assert len(calls) <= 1+(n*k+5).bit_length()
                    controls += 1
    return controls


def one_scale():
    checks = 0
    for n in range(1,8):
        for threshold in range(1,1+(1<<n)):
            for eps in (Q(1,4),Q(1,9)):
                result = scale_comparison(n,threshold,eps)
                if result is None:
                    assert (1+eps)*threshold > 1<<n
                else:
                    k,j = result
                    assert 0 <= j <= n*k+4
                    assert 128*threshold**k <= 1<<j
                    assert 16*ceil((1+eps)*threshold)**k >= 8*(1<<j)
                checks += 1
    return checks


def calibrated_lift():
    declared, rows, switch = powered_reference_source(1, [(-1,)], 1, 2)
    lifted, physical_source = balanced_source(declared, rows)
    checked = 0
    for word in range(1<<declared):
        fill = extend_word(declared+2,word)
        assert passes(fill,physical_source) == passes(word,rows)
        checked += 1
    assert len(canonical_input(2, [(1,1),(1,-1),(1,),(-2,-2)])) == 2
    assert rational_root_of_two(-9,3,Q(1,4)) == Q(1,8)
    return switch,lifted,checked


if __name__ == "__main__":
    print("literal powered comparison assignments", explicit_counts(), flush=True)
    print("adversarial middle answers, count estimates and single thresholds", uncertain_search(), one_scale(), flush=True)
    print("reference bit, literal lifted size and full old controls", calibrated_lift(), flush=True)
