"""Approximate raw witness counts using only constant-gap reference-bit decisions."""

from fractions import Fraction as Q
from math import ceil, comb

from balanced_native_witnesses_from_seven_windows import reference_switch


def canonical_input(n, clauses):
    if type(n) is not int or n < 0:
        raise ValueError("supply a nonnegative raw variable count")
    normalized = set()
    for row in clauses:
        if len(row) > 3 or any(type(v) is not int or not 1 <= abs(v) <= n for v in row):
            raise ValueError("expected signed raw clauses of length at most three")
        literals = set(row)
        if not any(-v in literals for v in literals):
            normalized.add(tuple(sorted(literals,key=abs)))
    return sorted(normalized, key=lambda row: (len(row), row))


def powered_reference_source(n, clauses, copies, j):
    """Both switch sectors have the same unneeded padding on a fixed size template."""
    if type(copies) is not int or copies < 1:
        raise ValueError("positive integer copy count required")
    original = canonical_input(n, clauses)
    rows = []
    for i in range(copies):
        delta = n*i
        rows.extend(tuple(v+delta if v>0 else v-delta for v in row) for row in original)
    width = n*copies+4
    used, guarded, switch = reference_switch(width, rows, j)
    declared = width+1+copies*8*comb(n,3)
    assert used <= declared
    return declared, guarded, switch


def scale_comparison(n, threshold, epsilon):
    """Return (k,j) for W <= threshold versus W >= (1+epsilon)*threshold.

    None means the upper promise is impossible for n Boolean variables.
    """
    epsilon = Q(epsilon)
    if type(n) is not int or n < 0 or type(threshold) is not int or threshold < 1 or not 0 < epsilon <= Q(1,4):
        raise ValueError("invalid positive comparison scale or requested accuracy")
    if (1+epsilon)*threshold > 1<<n:
        return None
    copies = ceil(16/epsilon)
    index = (128*threshold**copies-1).bit_length()
    return copies, index


def rational_root_of_two(exponent, degree, epsilon):
    """Enclose 2**(exponent/degree) by dyadics and return a relative approximation."""
    lower = Q(2) ** (exponent//degree)
    if exponent % degree == 0:
        return lower
    upper = 2*lower
    radicand = Q(2)**exponent
    while upper-lower > epsilon*lower/8:
        mid = (upper+lower)/2
        if mid**degree <= radicand:
            lower = mid
        else:
            upper = mid
    return (lower+upper)/2


def count_with_comparisons(n, epsilon, higher):
    """higher(k,j) recognizes the high and low physical promises; midrange answers are arbitrary."""
    epsilon = Q(epsilon)
    if type(n) is not int or n < 0 or not 0 < epsilon <= Q(1,4):
        raise ValueError("expected a nonnegative width and accuracy in (0,1/4]")
    copies = ceil(16/epsilon)
    if not higher(copies,0):
        return Q(0)
    low, high = 0, n*copies+5
    while high-low > 1:
        mid = (low+high)//2
        if higher(copies,mid):
            low = mid
        else:
            high = mid
    return rational_root_of_two(low-4,copies,epsilon)
