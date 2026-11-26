"""Check the full Krylov-stratified law and the two simultaneous shift repairs."""
from collections import Counter
from fractions import Fraction
from itertools import product

from low_degree_invertible_matrices import add, all_matrices, invert, mul, unit


def check_laws(n):
    arrays = all_matrices(n)
    group = [(g, invert(g)) for g in arrays if invert(g) is not None]
    total = Counter()
    survive = Fraction(1)
    charts = 0
    for r in range(1,n+1):
        stop = Fraction(1 << r, 1 << n)
        probability = survive * stop
        survive *= 1-stop
        tails = list(product(range(1 << n), repeat=n-r))
        per_chart = probability / (len(group) * (1 << r) * len(tails))
        shift = tuple(1 << i for i in range(1,r))
        ref_zero = shift + (1,) + unit(n)[r:]
        ref_one = add(shift+(0,),unit(r)) + unit(n)[r:]
        assert invert(ref_zero) is not None and invert(ref_one) is not None
        for c,tail in product(range(1 << r),tails):
            canonical = shift + (c,) + tail
            for actual,ref in ((canonical,ref_zero), (add(unit(n),canonical),ref_one)):
                diff = add(actual,ref)
                assert not any(diff[:r-1])
                assert sum(bool(v) for v in diff) <= n-r+1
            for g,inv in group:
                total[mul(g,mul(canonical,inv))] += per_chart
                charts += 1
    assert survive == 0
    assert set(total) == set(arrays)
    assert set(total.values()) == {Fraction(1,len(arrays))}
    return charts


if __name__ == '__main__':
    print(f'{sum(check_laws(n) for n in range(1,4))} weighted conjugacy charts '
          'recover all 530 matrices through dimension three, including both shift repairs')
