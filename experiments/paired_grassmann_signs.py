"""Evaluate the fixed two-copy Grassmann form on sparse clause/copy rows."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from semilinear_shift_grouping import independent


def full_rank(columns):
    return int(len(independent(columns)) == len(columns))


def compile_query(n, clauses, random_columns=None):
    ports = [(abs(lit)-1, int(lit > 0)) for clause in clauses for lit in clause]
    pairs = []
    k = 0
    for clause in clauses:
        assert clause
        for j, lit in enumerate(clause):
            good = 1 << (k+j)
            bad = good ^ (1 << (k+(j+1) % len(clause)))
            pairs.append((bad, good) if lit > 0 else (good, bad))
        k += len(clause)
    if random_columns is not None:
        for v in range(n):
            ports.append((v, None))
            pairs.append(tuple(c << k for c in random_columns[v]))
    else:
        for v in range(n):
            if all(u != v for u, _ in ports):
                ports.append((v, None))
                pairs.append((1 << len(pairs),) * 2)
    m = len(ports)
    copies = [None]*m
    for v in range(n):
        positions = [i for i, (u, _) in enumerate(ports) if u == v]
        for j, i in enumerate(positions):
            copies[i] = (1 << (m+i), 1 << (m+positions[(j+1) % len(positions)]))
    return pairs, copies, [v for v, _ in ports]


def survivors(pairs, copies):
    out = []
    for z in product((0, 1), repeat=len(pairs)):
        if full_rank([c[b] for pool in (pairs, copies) for c, b in zip(pool, z)]):
            out.append(z)
    return out


def solutions(n, clauses):
    return [w for w in product((0, 1), repeat=n) if
            all(any(w[abs(lit)-1] == (lit > 0) for lit in clause) for clause in clauses)]


def query_checks(rng):
    formulas = [(2, []), (1, [(1,), (-1,)]), (2, [(1,), (2,)]),
                (2, [(1, 2)]), (3, [(1, -1, 1), (-2, 3)]), (3, [(-1, -2), (-2, -3), (-3, -1)])]
    checks = complete = 0
    for n, clauses in formulas:
        words = solutions(n, clauses)
        for R in [None] + [[tuple(rng.randrange(1 << n) for _ in range(2)) for _ in range(n)]
                           for _ in range(16)]:
            a, b, owners = compile_query(n, clauses, R)
            actual = survivors(a, b)
            wanted = [tuple(w[v] for v in owners) for w in words if R is None or full_rank([p[z] for p,z in zip(R,w)])]
            assert set(actual) == set(wanted)
            if R is None:
                assert max((v.bit_count() for p in a+b for v in p), default=0) <= 2
            checks += 1
    for n, clauses in [(2, [(1,), (2,)]), (1, [(1,), (-1,)]), (2, [(1, 2)])]:
        hits = 0
        for entries in product(range(1 << n), repeat=2*n):
            R = list(zip(entries[::2], entries[1::2]))
            a, b, _ = compile_query(n, clauses, R)
            hits += len(survivors(a, b)) % 2
            complete += 1
        density = Fraction(hits, 1 << (2*n*n))
        if len(solutions(n, clauses)) == 1:
            assert density == Fraction(3, 8)
        assert (density >= Fraction(9, 32)) == bool(solutions(n, clauses))
    return checks, complete


def contraction_ranks(m):
    terms = [sum((3 << (4*i+2*b)) for i, b in enumerate(s)) for s in product((0, 1), repeat=m)]
    ranks = []
    for k in range(2*m+1):
        coordinates = {}
        columns = []
        for subset in combinations(range(4*m), k):
            support = sum(1 << i for i in subset)
            column = 0
            for term in terms:
                if support & term == support:
                    rest = term ^ support
                    index = coordinates.setdefault(rest, len(coordinates))
                    column |= 1 << index
            columns.append(column)
        ranks.append(len(independent(columns)))
    assert sum(ranks) == 6**m
    assert sum(comb(2*m,k) for k in range(2*m+1)) == 4**m
    return ranks


def doubled_holes():
    results = []
    for n in (2, 3):
        clauses = [tuple(j+1 if value else -j-1 for j,value in enumerate(w))
                   for w in product((0, 1), repeat=n)]
        assert not solutions(n, clauses)
        a, b, _ = compile_query(n, clauses)
        groups = {}
        for i, choices in enumerate(b):
            for value, row in enumerate(choices):
                groups.setdefault(row, []).append((i, value))
        pairs = list(groups.values())
        assert all(len(pair) == 2 for pair in pairs)
        def extend(index, red, blue):
            if index == len(pairs):
                return red, blue
            for first, second in (pairs[index], pairs[index][::-1]):
                r, s = red+[first], blue+[second]
                if all(full_rank([a[i][c] for i,c in color]) for color in (r,s)):
                    result = extend(index+1,r,s)
                    if result is not None:
                        return result
            return None
        red, blue = extend(0, [], [])
        assert len(set(red+blue)) == 2*len(a)
        for color in (red,blue):
            assert full_rank([b[i][c] for i,c in color])
        results.append([len(a), len(red), len(blue)])
    return results


if __name__ == '__main__':
    print('compiled queries, complete slice matrices', query_checks(Random(3881)))
    print('actual contraction ranks', [contraction_ranks(m) for m in range(1, 4)])
    print('two complementary common bases on empty coefficient', doubled_holes())
