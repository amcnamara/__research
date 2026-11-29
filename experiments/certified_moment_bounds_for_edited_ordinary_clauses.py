"""Sound named-word and Boolean moment bounds for a proper ternary source and its two readouts."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, isqrt

from finite_signed_triangle_rounding import ldlt_or_direction
from hidden_population_symmetry_and_literal_majority import majority_result
from positive_wire_contraction_for_the_robust_row_mean import recover_source
from preparing_biased_sections_through_random_cluster_bonds import coefficients
from recover_old_clauses_from_robust_reprints import decode_native, energy_interval
from signed_population_classes_on_robust_row_inputs import loss


@dataclass
class ScoreBounds:
    lower: int
    upper: int
    word: dict
    method: str
    iterations: int


def subset_masks(n, level):
    return [sum(1 << i for i in group) for k in range(min(n,level)+1)
            for group in combinations(range(n),k)]


def integer_target(clauses, names):
    index = {v:i for i,v in enumerate(names)}
    return {sum(1 << index[v] for v in term):-weight for term,weight in coefficients(clauses).items()}


def uniform_word(clauses):
    """Derandomize independent fair bits on the actual failure indicators."""
    names = sorted({abs(lit) for row in clauses for lit in row})
    word = {}
    for v in names:
        costs = []
        for b in (0,1):
            word[v] = b
            cost = 0
            for row in clauses:
                if not any(abs(lit) in word and word[abs(lit)] == int(lit > 0) for lit in row):
                    cost += 1 << sum(abs(lit) in word for lit in row)
            costs.append(cost)
        word[v] = int(costs[1] < costs[0])
    return word


def psd_response(moments, basis, tolerance):
    """A feasible scaled moment vector and a rational direction enclosing its worst PSD violation."""
    matrix = [[moments.get(a^b,0) for b in basis] for a in basis]
    factor, direction = ldlt_or_direction(matrix)
    if factor is not None:
        return F(1), None
    lo, hi = F(0), F(len(basis))
    while hi-lo > tolerance:
        mid = (lo+hi)/2
        shifted = [row.copy() for row in matrix]
        for i in range(len(basis)):
            shifted[i][i] += mid
        factor, witness = ldlt_or_direction(shifted)
        if factor is None:
            lo, direction = mid, witness
        else:
            hi = mid
    return 1+hi, direction


def square_coefficients(basis, direction):
    """Coefficients of eight times the normalized square, after Boolean reduction."""
    norm = sum(v*v for v in direction)
    support = [(mask,v) for mask,v in zip(basis,direction) if v]
    out = Counter({0:F(8)})
    for (a,x),(b,y) in combinations(support,2):
        out[a^b] += F(16*x*y,norm)
    return out


def moment_upper(coeff, accumulated, rounds):
    """Exact upper from a nonnegative sum of normalized squares and the remaining Walsh coefficients."""
    masks = (set(coeff)|set(accumulated))-{0}
    return (F(accumulated.get(0,0),rounds)
            +sum(abs(coeff.get(mask,0)+F(accumulated.get(mask,0),rounds)) for mask in masks))


def optimize_moments(names, numerator, denominator, level, accuracy, step_limit=None, known_upper=None):
    """Optimize a normalized Walsh score of coefficient mass <=7 at the chosen moment level."""
    accuracy = F(accuracy)
    if accuracy <= 0 or level < 1 or denominator < 1:
        raise ValueError("positive accuracy, level, and denominator required")
    if any(mask <= 0 or mask.bit_count() > 2*level for mask in numerator):
        raise ValueError("nonconstant objective must fit the moment level")
    coeff = {mask:F(a,denominator) for mask,a in numerator.items() if a}
    if sum(map(abs,coeff.values())) > 7:
        raise ValueError("score coefficient mass exceeds seven")
    basis = subset_masks(len(names),level)
    masks = subset_masks(len(names),2*level)[1:]
    D = max(1,len(masks))
    scale = ceil(128*D/accuracy)
    lattice = ceil(256*D*15*scale/accuracy)
    cap = scale**2 if step_limit is None else min(scale**2,max(0,step_limit))
    moments = {0:F(1)} | dict.fromkeys(masks,F(0))
    best = moments.copy()
    best_score = F(0)
    upper = sum(map(abs,coeff.values()))
    if known_upper is not None:
        upper = min(F(known_upper),upper)
    aggregate = Counter()
    count = 0
    for count in range(1,cap+1):
        correction, direction = psd_response(moments,basis,accuracy/128)
        value = sum(a*moments[mask] for mask,a in coeff.items())/correction
        if value > best_score:
            best_score = value
            best = {mask:x/correction for mask,x in moments.items()}
            best[0] = F(1)
        square = {} if direction is None else square_coefficients(basis,direction)
        aggregate.update(square)
        upper = min(upper,moment_upper(coeff,aggregate,count))
        if upper-best_score <= accuracy:
            break
        step = F(1,15*(1+isqrt(count-1)))
        for mask in masks:
            gradient = coeff.get(mask,0)+square.get(mask,0)
            candidate = min(F(1),max(F(-1),moments[mask]+step*gradient))
            moments[mask] = F(round(lattice*candidate),lattice)
    return upper, best_score, best, count


def score_candidates(clauses, words):
    scored = [(loss(clauses,word),word) for word in words]
    return min(scored,key=lambda pair:pair[0])


def certify_old(clauses, level, *, accuracy=F(1,1 << 22), step_limit=None, enumerate_small=True):
    """Always return a sound old optimum interval; level and any optional iteration budget are public."""
    clauses = tuple(tuple(row) for row in clauses)
    majority = majority_result(clauses)
    if level < 3:
        raise ValueError("old row nonnegativity uses Boolean moments through degree six")
    names = sorted(majority.word)
    m = len(clauses)
    candidates = [majority.word, uniform_word(clauses), dict.fromkeys(names,0), dict.fromkeys(names,1)]
    hi, word = score_candidates(clauses,candidates)
    if not hi:
        return ScoreBounds(0,hi,word,"perfect word",0)
    if len(names) <= level or (enumerate_small and len(names) <= 12):
        choices = (dict(zip(names,bits)) for bits in product(range(2),repeat=len(names)))
        optimum_word = min(choices,key=lambda x:loss(clauses,x))
        exact = loss(clauses,optimum_word)
        return ScoreBounds(exact,exact,optimum_word,"finite enumeration",0)
    weights = integer_target(clauses,names)
    upper, _, mu, count = optimize_moments(names,weights,m,level,accuracy,step_limit,known_upper=1)
    # Rows from a missing pre-edit name extend as zero correlations and are covered by the constants.
    for i in range(len(names)):
        for orientation in (-1,1):
            candidate = {v:int(orientation*(1 if mu[(1<<i)^(1<<j)] >= 0 else -1) < 0)
                         for j,v in enumerate(names)}
            cost = loss(clauses,candidate)
            if cost < hi:
                hi, word = cost, candidate
    return ScoreBounds(max(0,ceil(m*(1-upper)/8)),hi,word,"Boolean moments",count)


def numbered_result(parities, level, *, solver=certify_old, **options):
    clauses,gates,rows = recover_source(parities)
    result = solver(clauses,level,**options)
    m,lo,hi = len(clauses),result.lower,result.upper
    interval = (F(4*gates+2*lo,rows),
                F(4*gates+2*hi,rows)+2*(m+F(4*hi,3))/(497*rows)+F(1,1<<123))
    center = sum(interval)/2 if (interval[1]-interval[0])*(1<<21) <= 1 else None
    return result, interval, center


def anonymous_result(microscopic_clauses, level, *, solver=certify_old, **options):
    source = decode_native(microscopic_clauses)
    result = solver(source.clauses,level,**options)
    interval = energy_interval(source,result.lower,result.upper)
    center = sum(interval)/2 if (interval[1]-interval[0])*(1<<25) <= 1 else None
    return result, interval, center
