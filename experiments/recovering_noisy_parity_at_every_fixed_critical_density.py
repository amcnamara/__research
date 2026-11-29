"""Use open even-check configurations and their signed pair scores to recover the planted word."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb, factorial, isqrt, prod

from finite_signed_triangle_rounding import ldlt_or_direction
from one_hidden_sign_class_on_simple_ternary_parities import (
    cubic_kernel, read_parities, refine_signs, shuffled_entries,
)
from positive_wire_contraction_for_the_robust_row_mean import recover_source


def recovery_order(density, reliability=F(3,4)):
    density, reliability = F(density), F(reliability)
    if density <= 0 or not 0 < reliability <= 1:
        raise ValueError("expected positive scope density and sign reliability")
    if density**2*reliability**4/4 >= 10**9:
        return 2
    base = density*reliability**2/3
    def enough(r):
        return base.numerator**(2*r)*factorial(r) >= 8*r*10**9*base.denominator**(2*r)
    if enough(8):
        return 16
    low, high = 8, 16
    while not enough(high):
        low, high = high, 2*high
    # The ratio of consecutive lower bounds is base²*r, which is increasing.
    while low+1 < high:
        middle = (low+high)//2
        if enough(middle):
            high = middle
        else:
            low = middle
    return 2*high


def open_patterns(equations, order):
    if order < 2 or order % 2:
        raise ValueError("expected a positive even order")
    for checks in combinations(sorted(equations),order):
        if order == 2:
            ends = sorted(set(checks[0])^set(checks[1]))
            if len(ends) != 2:
                continue
        else:
            ends = cubic_kernel(checks,open_ends=True)
            if ends is None:
                continue
        yield tuple(ends), checks


def signed_pair_totals(equations, order):
    counts = Counter()
    total = 0
    for ends, checks in open_patterns(equations,order):
        counts[ends] += prod(equations[e] for e in checks)
        total += 1
    return counts, total


def feasible_pair_gram(weights, signal):
    """Unit diagonal, PSD, with large raw signed pair score if a near-target witness exists."""
    n = len(weights)
    coords = list(combinations(range(n),2))
    positive_gap = F(signal)/128
    target = 9*F(signal)/10
    lattice = ceil(256*(len(coords)+1)/positive_gap**2)
    cap = ceil(8*(len(coords)+1)/positive_gap**2)
    gram = [[F(i == j) for j in range(n)] for i in range(n)]
    normal_score = {(i,j):weights[i][j] for i,j in coords if weights[i][j]}
    for _ in range(cap):
        value = sum(a*gram[i][j] for (i,j),a in normal_score.items())
        if value < target-positive_gap:
            normal, change = normal_score, target-value
        else:
            shifted = [row.copy() for row in gram]
            for i in range(n):
                shifted[i][i] += positive_gap
            factor, direction = ldlt_or_direction(shifted)
            if factor is not None:
                return [[v/(1+positive_gap) for v in row] for row in shifted]
            norm = sum(v*v for v in direction)
            normal = {(i,j):2*direction[i]*direction[j]/norm for i,j in coords if direction[i] and direction[j]}
            change = -1-sum(a*gram[i][j] for (i,j),a in normal.items())
        norm = sum(a*a for a in normal.values())
        if not norm:
            return None
        for (i,j),a in normal.items():
            y = min(F(1),max(F(-1),gram[i][j]+change*a/norm))
            gram[i][j] = gram[j][i] = F(round(lattice*y),lattice)
    return None


def pair_seed(names, counts, total, signal):
    names = sorted(names)
    if not total:
        return None
    index = {v:i for i,v in enumerate(names)}
    n = len(names)
    weights = [[F(0)]*n for _ in range(n)]
    for (u,v),weight in counts.items():
        i,j = sorted((index[u],index[v]))
        weights[i][j] = weights[j][i] = F(weight,total)

    def best_rows(matrix):
        guesses = [dict.fromkeys(names,1)]
        guesses.extend({v:1 if row[j] >= 0 else -1 for j,v in enumerate(names)} for row in matrix)
        def objective(word):
            return sum(weight*word[u]*word[v] for (u,v),weight in counts.items())
        selected = max(guesses,key=objective)
        return selected if 2*objective(selected) >= signal*total else None

    quick = best_rows(weights)
    if quick is not None:
        return quick
    gram = feasible_pair_gram(weights,signal)
    return None if gram is None else best_rows(gram)


def critical_recovery(equations, density, coins, *, order=None):
    """The theorem uses automatic order selection. A specified order exposes finite controls."""
    density = F(density)
    if density <= 0:
        raise ValueError("expected positive critical scope density")
    names = {v for e in equations for v in e}
    n, q = len(names), len(equations)
    N = comb(n,3)
    if not N or not q:
        return None
    if order is None:
        order = recovery_order(density)
    if order > q:
        return None
    target = min(q//4,int(density*isqrt(n**3)/4))
    width = N.bit_length()+10
    threshold = ((1<<width)*target)//N
    size = sum(coins.getrandbits(width) < threshold for _ in range(N))
    if size > q//2 or size < order:
        return None
    entries = shuffled_entries(equations,coins)
    counts,total = signed_pair_totals(dict(entries[:size]),order)
    seed = pair_seed(names,counts,total,F(3,4)**order)
    return None if seed is None else refine_signs(seed,entries[size:])


def recover_numbered(parities, density, coins, *, order=None):
    clauses, _, _ = recover_source(parities)
    equations = read_parities(clauses)
    return critical_recovery(equations,density,coins,order=order), clauses
