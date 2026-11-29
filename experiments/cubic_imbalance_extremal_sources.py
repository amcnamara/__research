"""Connected extremal covariance controls and exact-density proper inputs for the original gap."""

from collections import Counter
from itertools import product
from math import isqrt

from mixed_nae_rounding_at_the_original_clause_cutoff import partial_quadratic_print


def prime_at_least(bound):
    p = max(3, bound)
    p += not p % 2
    while any(p % k == 0 for k in range(3, isqrt(p)+1, 2)):
        p += 2
    return p


def curve_scope_lift(clauses, minimum_prime=3):
    """Separate parallel scopes by disjoint parabolas, with cube discrepancy ≤1/(8 sqrt(p))."""
    clauses = tuple(tuple(sorted(row, key=abs)) for row in clauses)
    counts = Counter(tuple(map(abs, row)) for row in clauses)
    p = prime_at_least(max(minimum_prime, *counts.values()))
    used = Counter()
    def label(lit, i):
        name = (abs(lit)-1)*p*p+i+1
        return name if lit > 0 else -name
    for row in clauses:
        scope = tuple(map(abs, row))
        tag = used[scope]
        used[scope] += 1
        for i, j in product(range(p*p), repeat=2):
            x, y = divmod(i, p)
            a, b = divmod(j, p)
            for u in range(p):
                k = ((x+a+u) % p)*p+(y+b+u*u+tag) % p
                yield label(row[0], i), label(row[1], j), label(row[2], k)


def exact_density_print(source, retained, converted):
    """Join independent raw and balanced copies at one common old site, retaining every optimum."""
    if min(retained, converted) < 0 or retained+converted == 0:
        raise ValueError("at least one copy is required")
    source = tuple(source)
    anchor = abs(source[0][0])
    fresh = 1
    for j in range(retained+converted):
        names = {anchor: 1}
        block = source if j < retained else partial_quadratic_print(source, 0, 1)
        for row in block:
            out = []
            for lit in row:
                if abs(lit) not in names:
                    fresh += 1
                    names[abs(lit)] = fresh
                out.append(names[abs(lit)] if lit > 0 else -names[abs(lit)])
            yield tuple(out)


def covariance_chain(types, width):
    """Each block uses three clone parts. A fresh bridge literal can enforce odd parity at every join."""
    if not types or min(types) < 3 or max(types) > 4 or width < 1:
        raise ValueError("expected clause types 3 or 4 and a positive block width")
    groups, rows = [], []
    next_name = 1
    for kind in types:
        parts = []
        for _ in range(3):
            parts.append(tuple(range(next_name, next_name+width)))
            next_name += width
        groups.append(parts)
        for row in product(*parts):
            rows.append(row)
            if kind == 3:
                rows.append(tuple(-v for v in row))
    bridges = []
    for left, right in zip(groups, groups[1:]):
        bridge = (left[0][0], right[1][0], next_name)
        next_name += 1
        bridges.append(bridge)
        rows.append(bridge)
    return rows, groups, bridges


def perfect_block_words(types, groups, bridges):
    allowed = {3: [v for v in product((0, 1), repeat=3) if 0 < sum(v) < 3],
               4: [v for v in product((0, 1), repeat=3) if sum(v) % 2]}
    for assignments in product(*(allowed[t] for t in types)):
        word = {v: bit for parts, values in zip(groups, assignments)
                for part, bit in zip(parts, values) for v in part}
        for a, b, z in bridges:
            word[z] = 1^word[a]^word[b]
        yield word
