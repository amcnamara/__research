"""Read a nearly population-symmetric source using literal majority and the ordinary cubic test."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, isqrt

from mixed_nae_rounding_at_the_original_clause_cutoff import mixed_pass
from positive_wire_contraction_for_the_robust_row_mean import recover_source, row_estimate
from preparing_biased_sections_through_random_cluster_bonds import coefficients
from signed_population_classes_on_robust_row_inputs import loss


@dataclass
class MajorityResult:
    word: dict
    loss: int
    nonlinear_mass: int
    cubic_mass: int


def majority_result(clauses):
    clauses = tuple(tuple(row) for row in clauses)
    signs = Counter()
    for row in clauses:
        if len(row) != 3 or len({abs(v) for v in row}) != 3 or any(type(v) is not int or not v for v in row):
            raise ValueError("expected proper signed ternary clauses")
        for v in row:
            signs[abs(v)] += 1 if v > 0 else -1
    if not signs:
        raise ValueError("expected a nonempty formula")
    word = {v: int(margin > 0) for v, margin in signs.items()}
    table = coefficients(clauses)
    return MajorityResult(word, loss(clauses, word), sum(abs(a) for term, a in table.items() if len(term) >= 2),
                          sum(abs(a) for term, a in table.items() if len(term) == 3))


def prefix_profile(clauses):
    """For every incidence prefix, count fully contained physical rows and low-touch Fourier mass."""
    names = Counter(abs(v) for row in clauses for v in row)
    ordered = sorted(names, key=lambda v: (-names[v], v))
    rank = {v: j+1 for j, v in enumerate(ordered)}
    table = coefficients(clauses)
    n = len(ordered)
    inside_rows, inside_nonlin, inside_cubic = ([0]*(n+1) for _ in range(3))
    for row in clauses:
        inside_rows[max(rank[abs(v)] for v in row)] += 1
    for term, a in table.items():
        if len(term) >= 2:
            last = max(rank[v] for v in term)
            inside_nonlin[last] += abs(a)
            if len(term) == 3:
                inside_cubic[last] += abs(a)
    nonlin, cubic, rows = sum(inside_nonlin), sum(inside_cubic), 0
    for h in range(n+1):
        rows += inside_rows[h]
        nonlin -= inside_nonlin[h]
        cubic -= inside_cubic[h]
        yield h, rows, nonlin, cubic


def certified_minimum(clauses, minimum_class_size, uniform_error):
    """The inputs L and E are promised bounds; the algorithm that chooses the word needs neither."""
    m, L, E = len(clauses), minimum_class_size, F(uniform_error)
    if L < 1 or E < 0:
        raise ValueError("expected a positive minimum size and nonnegative pointwise error")
    result = majority_result(clauses)
    lower = 0
    for h, rows, low_touch, _ in prefix_profile(clauses):
        oscillation = min(F(m), 2*E+F(3*m*h, L)) if h else F(0)
        lower = max(lower, ceil(F(rows, 8)-oscillation), ceil(result.loss-F(low_touch, 4)-oscillation))
    return lower, result


def estimate_numbered_majority(parities):
    clauses, gates, rows = recover_source(parities)
    result = majority_result(clauses)
    estimate, _ = row_estimate(len(clauses), gates, rows, result.loss)
    return estimate, clauses, result


def hidden_class_pass(clauses, **rounding):
    """Score the majority candidate, then use the input-visible mixed constructor on the same original rows."""
    clauses = tuple(clauses)
    candidate = majority_result(clauses)
    if 32*candidate.loss < 3*len(clauses):
        return candidate.word
    return mixed_pass(clauses, **rounding)


def floor_power(base, exponent):
    """Exact integer part for a nonnegative rational exponent."""
    exponent = F(exponent)
    if base < 1 or exponent < 0:
        raise ValueError("expected a positive base and a nonnegative exponent")
    target = base**exponent.numerator
    degree = exponent.denominator
    low, high = 1, 1 << ((target.bit_length()+degree-1)//degree)
    while low+1 < high:
        middle = (low+high)//2
        if middle**degree <= target:
            low = middle
        else:
            high = middle
    return low


def size_certifies_bound(m, alpha, nu, kappa, *, estimate):
    """A sufficient inequality involving only public size and the fixed promise exponents."""
    alpha, nu, kappa = map(F, (alpha, nu, kappa))
    if alpha <= (F(1, 2) if estimate else F(1, 3)) or alpha+2*nu <= 1 or min(nu, kappa) < 0:
        raise ValueError("exponents outside the strict constructive region")
    L, E = floor_power(m, alpha), kappa*m/floor_power(m, nu)
    if L < 5 or comb(L, 3) < 2*m or (estimate and comb(L, 2) < 6*m):
        return False
    degree = 1
    while degree <= 2*m:
        oscillation = 2*E+F(9*m*m, L*degree)
        count = (3 if estimate else 1)*degree
        root = isqrt(count-1)+1
        tail = 3456*E*root
        if estimate and oscillation+tail/4 <= F(m, 1 << 18):
            return True
        if not estimate and 8*oscillation+tail <= F(m, 2):
            return True
        degree *= 2
    return False


def exhaustive_word(clauses):
    names = sorted({abs(lit) for row in clauses for lit in row})
    candidates = (dict(zip(names, bits)) for bits in product((0, 1), repeat=len(names)))
    return min(candidates, key=lambda word: loss(clauses, word))


def promised_pass(clauses, alpha, nu, kappa):
    clauses = tuple(tuple(row) for row in clauses)
    large = size_certifies_bound(len(clauses), alpha, nu, kappa, estimate=False)
    word = hidden_class_pass(clauses, deterministic=True)
    if word is None and not large:
        word = exhaustive_word(clauses)
    if word is not None and 32*loss(clauses, word) < 3*len(clauses):
        return word
    return None


def promised_row_estimate(parities, alpha, nu, kappa):
    clauses, gates, rows = recover_source(parities)
    m = len(clauses)
    large = size_certifies_bound(m, alpha, nu, kappa, estimate=True)
    lower, candidate = certified_minimum(clauses, floor_power(m, alpha), F(kappa)*m/floor_power(m, nu))
    word = candidate.word if large or (candidate.loss-lower)*(1 << 18) <= m else exhaustive_word(clauses)
    center, _ = row_estimate(m, gates, rows, loss(clauses, word))
    return center, clauses, word


def random_matchings(size, rounds, coins):
    """A single seeded table can be used for all old clauses and all signings of the chosen size."""
    if min(size, rounds) < 1:
        raise ValueError("size and number of matching rounds must be positive")
    for _ in range(rounds):
        second, third = list(range(size)), list(range(size))
        coins.shuffle(second)
        coins.shuffle(third)
        yield from zip(range(size), second, third)


def connecting_matchings(size):
    """The identity layer and one cyclic shift join every lift of a connected source."""
    for i in range(size):
        yield i, i, i
        yield i, (i+1) % size, i


def lazy_torus_neighbors(side, v):
    """Uniform 16-choice lazy Margulis–Gabber–Galil walk, including loop multiplicities."""
    x, y = divmod(v, side)
    yield from (v,)*8
    for sign in (1, -1):
        for offset in (0, 1):
            yield ((x+sign*(2*y+offset)) % side)*side + y
            yield x*side+(y+sign*(2*x+offset)) % side


def walk_matchings(side, power):
    """Literal three-layer walks obtained from two independent powered steps out of the center."""
    if side < 1 or power < 0:
        raise ValueError("positive side and nonnegative power required")
    for v in range(side*side):
        paths = Counter({v: 1})
        for _ in range(power):
            later = Counter()
            for u, count in paths.items():
                for w in lazy_torus_neighbors(side, u):
                    later[w] += count
            paths = later
        for (a, c1), (b, c2) in product(paths.items(), repeat=2):
            for _ in range(c1*c2):
                yield a, v, b


def sparse_clone_print(source, size, addresses):
    addresses = tuple(addresses)
    for row in source:
        for address in addresses:
            yield tuple((1 if lit > 0 else -1)*((abs(lit)-1)*size+i+1)
                        for lit, i in zip(row, address))


def mean_independent_representatives(source, groups):
    """Evaluate the original expected clause loss from independent uniform clone representatives."""
    density = {v: F(sum(bits), len(bits)) for v, bits in groups.items()}
    result = 0
    for row in source:
        term = 1
        for lit in row:
            term *= density[abs(lit)] if lit < 0 else 1-density[abs(lit)]
        result += term
    return result
