"""Input-only original clause passes from the uncanceled cubic mass and one common signed Gram."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, factorial, isqrt, lcm
from random import SystemRandom

from finite_signed_triangle_rounding import integer_vectors, ldlt_or_direction
from large_signed_classes_on_ordinary_gap_and_row_inputs import grouped_corners, paired_triangle
from signed_population_classes_on_robust_row_inputs import loss


def constraints(clauses):
    """Pair as many even and odd corners as possible on each printed scope."""
    groups, reference = grouped_corners(clauses)
    tests = []
    for even, odd in groups.values():
        pairs = min(len(even), len(odd))
        tests.extend(paired_triangle(a, b, reference) for a, b in zip(even, odd))
        tests.extend((*row, reference) for row in even[pairs:]+odd[pairs:])
    return tests, reference


def arctan_bounds(q, terms):
    value = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(terms))
    adjacent = value+F((-1)**terms, (2*terms+1)*q**(2*terms+1))
    return min(value, adjacent), max(value, adjacent)


def tri_bad_interval(terms):
    """Rigorous interval for 1−3 arccos(−1/3)/(2π)."""
    a, b = arctan_bounds(5, terms)
    c, d = arctan_bounds(239, terms)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    values = [F(comb(2*j, j), 4**j*(2*j+1)*3**(2*j+1)) for j in range(terms+1)]
    arc_lo = sum(values[:-1])
    arc_hi = arc_lo + F(9, 8)*values[-1]
    return F(1, 4)-3*arc_hi/(2*pi_lo), F(1, 4)-3*arc_lo/(2*pi_hi)


def passing_margin(m, unmatched):
    if m < 1 or not 0 <= unmatched <= m or (m-unmatched) % 2:
        raise ValueError("invalid counts of paired and unpaired old clauses")
    terms = 2
    pairs = (m-unmatched)//2
    while True:
        low, high = tri_bad_interval(terms)
        lower = F(3, 32) - (pairs*high+F(unmatched, 8))/m
        upper = F(3, 32) - (pairs*low+F(unmatched, 8))/m
        if upper < 0:
            return None
        if lower > 0 and upper < 2*lower:
            return lower
        terms *= 2


class GaussianQuantiles:
    """Draw dyadic quantiles of an explicitly integrated even Taylor polynomial."""
    def __init__(self, required_mesh):
        self.mesh = 1 << (ceil(required_mesh)-1).bit_length()
        t = 2+isqrt(2*self.mesh.bit_length())
        self.limit = t*self.mesh
        degree = 3*t*t+(t*self.mesh).bit_length()+4
        degree += degree % 2
        denominator = 2**degree * factorial(degree) * lcm(*range(1, 2*degree+2, 2))
        self.coefficients = tuple((-1)**j * (denominator // (2**j*factorial(j)*(2*j+1)))
                                  * self.mesh**(2*(degree-j)) for j in reversed(range(degree+1)))
        self.mass = self.integral(self.limit)

    def integral(self, k):
        square, value = k*k, 0
        for coefficient in self.coefficients:
            value = value*square+coefficient
        return k*value

    def quantile(self, index):
        lo, hi = -self.limit, self.limit
        target = (2*index+1-self.mesh)*self.mass
        while lo < hi:
            k = (lo+hi)//2
            if self.mesh*self.integral(k) < target:
                lo = k+1
            else:
                hi = k
        return lo

    def draw(self, coins):
        return self.quantile(coins.getrandbits(self.mesh.bit_length()-1))


def gram_inequalities(tests):
    """The three-literal sum and all three four-literal cross sums are linear in the Gram."""
    names = tuple(sorted({abs(v) for row in tests for v in row}))
    index = {v: j for j, v in enumerate(names)}
    inequalities = set()
    for row in tests:
        cuts = (tuple(combinations(range(3), 2)),) if len(row) == 3 else (
            ((0, 2), (0, 3), (1, 2), (1, 3)),
            ((0, 1), (0, 3), (2, 1), (2, 3)),
            ((0, 1), (0, 2), (3, 1), (3, 2)),
        )
        for cut in cuts:
            terms = []
            for j, k in cut:
                a, b = row[j], row[k]
                u, v = sorted((index[abs(a)], index[abs(b)]))
                terms.append((u, v, 1 if a*b > 0 else -1))
            inequalities.add((tuple(sorted(terms)), -1 if len(row) == 3 else 0))
    return names, tuple(sorted(inequalities))


def feasible_vectors(tests, margin, *, step_cap=None):
    """Rational projections have a polynomial cutoff, also on an infeasible input."""
    names, inequalities = gram_inequalities(tests)
    return feasible_gram_vectors(names, inequalities, margin, step_cap=step_cap)


def feasible_gram_vectors(names, inequalities, margin, *, step_cap=None):
    """Unit diagonal and rational off-diagonal halfspaces with squared normal norm at most four."""
    n = len(names)
    coords = tuple(combinations(range(n), 2))
    eps = (margin/16)**2
    lattice = ceil(256*(len(coords)+1)/eps**2)
    budget = ceil(8*(len(coords)+1)/eps**2)
    if step_cap is not None:
        budget = min(budget, step_cap)
    gram = [[F(i == j) for j in range(n)] for i in range(n)]
    for step in range(budget):
        for terms, bound in inequalities:
            violation = sum(a*gram[i][j] for i, j, a in terms)-bound
            if violation > eps:
                normal = {(i, j): -a for i, j, a in terms}
                break
        else:
            shifted = [row.copy() for row in gram]
            for i in range(n):
                shifted[i][i] += eps
            factor, d = ldlt_or_direction(shifted)
            if factor is not None:
                vectors = integer_vectors(factor, 1+eps, ceil(32*n/margin))
                return dict(zip(names, vectors)), step
            norm = sum(x*x for x in d)
            normal = {(i, j): 2*d[i]*d[j]/norm for i, j in coords if d[i] and d[j]}
            violation = -1-sum(a*gram[i][j] for (i, j), a in normal.items())
        norm = sum(a*a for a in normal.values())
        for (i, j), a in normal.items():
            value = min(F(1), max(F(-1), gram[i][j]+violation*a/norm))
            gram[i][j] = gram[j][i] = F(round(value*lattice), lattice)
    return None, budget


def rounded_word(vectors, normal):
    return {v: int(sum(a*b for a, b in zip(row, normal)) < 0) for v, row in vectors.items()}


def conditional_mixed_word(vectors, tests, atoms):
    """Choose each normal coordinate by conditional expectation of the actual mixed loss."""
    n = len(next(iter(vectors.values())))
    grid = tuple(Counter(atoms).items())
    if not grid:
        raise ValueError("the coordinate law must have positive mass")
    records = []
    for row, repeats in Counter(tests).items():
        columns = tuple(zip(*(tuple((1 if lit > 0 else -1)*a for a in vectors[abs(lit)]) for lit in row)))
        # Rounding uses spin +1 at zero, so a negative literal has a strict positivity test at a tie.
        negative = tuple(lit < 0 for lit in row)
        zero = (0,)*len(row)
        tables = [{} for _ in range(n+1)]
        tables[n] = {zero: 1}
        for j in reversed(range(1, n)):
            table = Counter()
            for suffix, count in tables[j+1].items():
                for z, mass in grid:
                    value = tuple(x+z*a for x, a in zip(suffix, columns[j]))
                    table[value] += count*mass
            tables[j] = table
        records.append((repeats, columns, negative, tables, list(zero)))
    picked = []
    for j in range(n):
        def cost(z):
            total = 0
            for repeats, columns, negative, tables, prefix in records:
                a = [x+z*v for x, v in zip(prefix, columns[j])]
                for suffix, count in tables[j+1].items():
                    signs = tuple(x+y > 0 if neg else x+y >= 0 for x, y, neg in zip(a, suffix, negative))
                    if all(signs) or not any(signs):
                        total += repeats*count
            return total
        pick = min((z for z, _ in grid), key=cost)
        picked.append(pick)
        for _, columns, _, _, prefix in records:
            for i, a in enumerate(columns[j]):
                prefix[i] += pick*a
    return rounded_word(vectors, picked)


def mixed_pass(clauses, *, coins=None, deterministic=False):
    clauses = tuple(tuple(row) for row in clauses)
    if not clauses or any(len(row) != 3 or len({abs(v) for v in row}) != 3 or
                          any(type(v) is not int or not v for v in row) for row in clauses):
        raise ValueError("expected a nonempty proper signed ternary source")
    tests, root = constraints(clauses)
    margin = passing_margin(len(clauses), sum(len(t) == 4 for t in tests))
    if margin is None:
        return None
    old = sorted({abs(v) for row in clauses for v in row})
    def verified(bits):
        word = {v: bits.get(v, 0)^bits.get(root, 0) for v in old}
        return word if 32*loss(clauses, word) < 3*len(clauses) else None
    vectors, _ = feasible_vectors(tests, margin, step_cap=32*len(old)**2)
    if vectors is None and len(old) <= 14:
        for bits in product((0, 1), repeat=len(old)):
            word = verified(dict(zip(old, bits)))
            if word is not None:
                return word
        return None
    if vectors is None:
        vectors, _ = feasible_vectors(tests, margin)
    if vectors is None:
        return None
    n = len(vectors)
    grid = GaussianQuantiles(256*n/margin)
    if deterministic:
        for j in range(n):
            word = verified({v: int(row[j] < 0) for v, row in vectors.items()})
            if word is not None:
                return word
        for a in range(1 << (n-1).bit_length()):
            normal = [-1 if (a & j).bit_count() % 2 else 1 for j in range(n)]
            word = verified(rounded_word(vectors, normal))
            if word is not None:
                return word
        if len(old) <= 14:
            for bits in product((0, 1), repeat=len(old)):
                word = verified(dict(zip(old, bits)))
                if word is not None:
                    return word
            return None
        return verified(conditional_mixed_word(vectors, tests, (grid.quantile(i) for i in range(grid.mesh))))
    if coins is None:
        coins = SystemRandom()
    for _ in range(ceil(2/margin)):
        word = verified(rounded_word(vectors, [grid.draw(coins) for _ in range(n)]))
        if word is not None:
            return word
    return None


def partial_quadratic_print(source, retained, converted):
    """Keep raw copies and add independent four-row, fully cubic-balanced OR gadgets."""
    source = tuple(source)
    if min(retained, converted) < 0 or not retained+converted:
        raise ValueError("at least one copy is required")
    fresh = 1+max(abs(v) for row in source for v in row)
    for row in source:
        yield from (row,)*retained
        a, b, c = row
        for _ in range(converted):
            y, z = fresh, fresh+1
            fresh += 2
            yield a, b, y
            yield -a, -b, -y
            yield -y, c, z
            yield -y, c, -z
