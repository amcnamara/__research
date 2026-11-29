"""Conditional probabilities for protected true literals on a pair-linear ordinary source."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, lcm


@cache
def ordered_moment(powers):
    """Integral on an ordered simplex for independent ranks uniform on [1/2,1]."""
    polynomial = {0: Fraction(1)}
    for exponent in powers:
        primitive = Counter()
        for degree, coefficient in polynomial.items():
            new_degree = degree + exponent + 1
            value = coefficient / new_degree
            primitive[new_degree] += value
            primitive[0] -= value / 2**new_degree
        polynomial = primitive
    return 2**len(powers) * sum(polynomial.values())


@cache
def free_probability(opposite):
    return sum((-1)**j * comb(opposite, j) * ordered_moment((2*j,)) for j in range(opposite + 1))


def component_inventory(limit):
    """Connected simple bipartite graphs of maximum degree two, excluding isolates."""
    components = []
    for size in range(2, 2 * limit + 1):
        for cycle in (False, True):
            if cycle and (size < 4 or size % 2):
                continue
            for start in range(1 + size % 2):
                sides = [(j + start) % 2 for j in range(size)]
                left = [v for v in range(size) if not sides[v]]
                right = [v for v in range(size) if sides[v]]
                r, s = len(left), len(right)
                if max(r, s) > limit:
                    continue
                edges = [(v, v+1) for v in range(size-1)]
                if cycle:
                    edges.append((size-1, 0))
                polynomial = Counter()
                for mask in range(1 << size):
                    a = sum(mask >> v & 1 for v in left)
                    b = sum(mask >> v & 1 for v in right)
                    t = sum((mask >> u) & (mask >> v) & 1 for u, v in edges)
                    polynomial[a, b, t] += 1
                components.append((r, s, len(edges), polynomial))
    return components


def multiply(left, right):
    result = Counter()
    for (a,b,t), count in left.items():
        for (c,d,u), other in right.items():
            result[a+c,b+d,t+u] += count * other
    return result


def pair_envelope(limit):
    """Exact largest excess joint probability at each count of aligned shared sites."""
    moments = {}
    for a,b in product(range(limit+1), repeat=2):
        for t in range(2*min(a,b)+1):
            value = ordered_moment((2*a,2*b-t)) + ordered_moment((2*b,2*a-t))
            moments[a,b,t] = (-1)**(a+b) * value
    scale = lcm(*(p.denominator for p in moments.values()))
    integers = {key:int(value*scale) for key,value in moments.items()}

    @cache
    def cost(a, b, t, isolated_left, isolated_right):
        return sum(comb(isolated_left,i) * comb(isolated_right,j) * integers[a+i,b+j,t]
                   for i in range(isolated_left+1) for j in range(isolated_right+1))

    components = component_inventory(limit)
    best = {}
    graphs = 0

    def visit(start, used_left, used_right, shared, polynomial):
        nonlocal graphs
        for r in range(used_left, limit+1):
            for s in range(used_right, limit+1):
                v = sum(c * cost(a,b,t,r-used_left,s-used_right) for (a,b,t),c in polynomial.items())
                key = (r,s,shared)
                best[key] = max(best.get(key,0),v)
                graphs += 1
        for i in range(start,len(components)):
            a,b,h,p = components[i]
            if used_left+a<=limit and used_right+b<=limit:
                visit(i,used_left+a,used_right+b,shared+h,multiply(polynomial,p))

    visit(0,0,0,0,{(0,0,0):1})
    return {key:Fraction(value,scale) for key,value in best.items()}, graphs


THIN = tuple(map(Fraction, ("1/5", "12/25", "48/53", "1", "1", "1", "1")))
SHARED = tuple(Fraction(x,10000) for x in (0,119,106,19,16,7,3))
BASE = tuple(Fraction(x,10000) for x in (400,400,400,258,64,26,11))


def literal_credit(opposite):
    return THIN[opposite]*free_probability(opposite)-BASE[opposite] if opposite < len(THIN) else 0


def site_credit(positive, negative):
    a = SHARED[positive] if positive < len(SHARED) else 0
    b = SHARED[negative] if negative < len(SHARED) else 0
    return (positive*literal_credit(negative) + negative*literal_credit(positive)
            - 2*positive*negative*max(a,b))


def mean_loss_bound(rows):
    """A source-specific upper bound for one update with continuous priorities."""
    from protected_literal_witness import source_rows
    rows = source_rows(rows)
    pairs = {p for row in rows for p in combinations(sorted(map(abs,row)),2)}
    if len(pairs) != 3*len(rows):
        raise ValueError("the certificate requires pair-linear clause supports")
    counts = Counter(lit for row in rows for lit in row)
    total = sum(site_credit(counts[v],counts[-v]) for v in {abs(lit) for lit in counts})
    return Fraction(len(rows)-total,8)


def verify_certificate():
    table, graphs = pair_envelope(6)
    for (k,j,h), probability in table.items():
        bound = BASE[k]+BASE[j]+h*(SHARED[k]+SHARED[j])
        assert 2*THIN[k]*THIN[j]*probability <= bound
    minima = [min(3*site_credit(a,d-a)/d for a in range(d+1)) for d in range(1,9)]
    assert min(minima[:7]) == Fraction(394229,1568000)
    assert minima[7] == Fraction(672601,3360000)
    return graphs, len(table), minima
