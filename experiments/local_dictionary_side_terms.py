"""Replay named-label certificates and test the shared affine-factor boundary."""

from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, product
from math import log
from operator import mul
from random import Random


def coordinates(columns, vector, prime):
    """Coordinates in an independent list, or None outside its span."""
    matrix = [list(row) + [v] for row, v in zip(zip(*columns), vector)] if columns else [[v] for v in vector]
    rank = len(columns)
    for j in range(rank):
        pivot = next(i for i in range(j, len(matrix)) if matrix[i][j] % prime)
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        inv = pow(matrix[j][j] % prime, -1, prime)
        matrix[j] = [a * inv % prime for a in matrix[j]]
        for i, row in enumerate(matrix):
            if i != j:
                matrix[i] = [(a - row[j] * b) % prime for a, b in zip(row, matrix[j])]
    if any(row[-1] % prime for row in matrix[rank:]):
        return None
    return tuple(row[-1] % prime for row in matrix[:rank])


def basis(columns, prime):
    pivots = []
    for i, vector in enumerate(columns):
        if coordinates([columns[j] for j in pivots], vector, prime) is None:
            pivots.append(i)
    return pivots


def coefficients(terms, prime):
    counts = Counter()
    for c, word in terms:
        counts[word] += c
    return {w: c % prime for w, c in counts.items() if c % prime}


def numeric(terms, tables, states, prime):
    return sum(c * reduce(mul, (table[a][u] for table, a, u in zip(tables, w, states)), 1)
               for c, w in terms) % prime


def sparse_complete(terms, tables, prime, exponent, component_bound=None):
    """All callers use nonzero, nonparallel dictionaries. Split components per layer."""
    emitted = []
    steps = 0

    def visit(layer, prefix, live):
        nonlocal steps
        if not live:
            return
        steps += 1
        if layer == len(tables):
            assert sum(c for c, _ in live) % prime == 0
            return
        table = tables[layer]
        groups = defaultdict(list)
        for coeff, word in live:
            groups[word[layer]].append((coeff, word))
        ordered = sorted(groups, key=lambda a: (-len(groups[a]), a))
        selected = [ordered[i] for i in basis([table[a] for a in ordered], prime)]
        expansions = {a: coordinates([table[b] for b in selected], table[a], prime)
                      for a in ordered}
        components = [{b} for b in selected]
        supports = {}
        for a, vector in expansions.items():
            supports[a] = {b for b, c in zip(selected, vector) if c}
            joined = [comp for comp in components if comp.intersection(supports[a])]
            components = [comp for comp in components if not comp.intersection(supports[a])]
            components.append(set.union(*joined))
        for component in components:
            labels = [a for a in ordered if component.intersection(supports[a])]
            if component_bound is not None:
                assert len(labels) - len(component) <= component_bound
            children = defaultdict(list)
            num_corrections = 0
            for a in labels:
                for c, w in groups[a]:
                    if a not in selected:
                        relation = [(1, a)] + [(-v, b) for b, v in zip(selected, expansions[a]) if v]
                        emitted.append((c, layer, prefix, w[layer+1:], relation))
                        num_corrections += 1
                    for b, v in zip(selected, expansions[a]):
                        if v:
                            children[b].append((c*v % prime, w))
            s = sum(len(groups[a]) for a in labels)
            assert sum(len(child)**exponent for child in children.values()) <= s**exponent + 1e-6
            assert sum(map(len, children.values())) >= s + num_corrections
            for b, child in children.items():
                visit(layer+1, prefix+(b,), child)

    visit(0, (), terms)
    result = [(coeff * v, prefix + (a,) + suffix)
              for coeff, _, prefix, suffix, rel in emitted for v, a in rel]
    assert coefficients(result, prime) == coefficients(terms, prime)
    return len(emitted), steps


def prefix_test(terms, tables, prime):
    rows = [(1,)*len(terms)]
    prefix_sizes = [1]
    for j, table in enumerate(tables):
        next_rows = [tuple(w * table[word[j]][x] % prime for w, (_, word) in zip(row, terms))
                     for row in rows for x in range(len(table[0]))]
        rows = [next_rows[i] for i in basis(next_rows, prime)]
        prefix_sizes.append(len(rows))
    zero = all(sum(w*c for w, (c, _) in zip(row, terms)) % prime == 0 for row in rows)
    return zero, max(prefix_sizes)


def unit(i, n):
    return tuple(int(i == j) for j in range(n))


def test_dictionaries():
    rng = Random(37121)
    totals = Counter()
    # Several independent circuits, a connected nullity-two dictionary, and one-hot columns.
    for prime in (2, 3, 5):
        for typ in ('onehot', 'components', 'connected'):
            for _ in range(9):
                rank = rng.randrange(3, 6)
                one = (1,) * rank
                columns = [unit(i, rank) for i in range(rank)] + [one]
                if typ == 'components':
                    columns = [col + (0,)*rank for col in columns] + [(0,)*rank + col for col in columns]
                if typ == 'connected':
                    columns.append((1, 1) + (0,)*(rank-2))
                k = 2 if typ == 'connected' else 1
                exponent = log(rank)/log((rank+1)/2) if typ == 'onehot' else log(2)/log((k+2)/(k+1))
                n = 3
                tables = [columns] * n
                terms = []
                for _ in range(4):
                    site = rng.randrange(n)
                    word = tuple(rng.randrange(len(columns)) for _ in range(n))
                    pivots = basis(columns, prime)
                    a = rng.choice(sorted(set(range(len(columns))) - set(pivots)))
                    v = coordinates([columns[b] for b in pivots], columns[a], prime)
                    for coeff, b in [(1, a)] + [(-c, b) for b, c in zip(pivots, v) if c]:
                        terms.append((coeff, word[:site] + (b,) + word[site+1:]))
                terms = [(c, w) for w, c in coefficients(terms, prime).items()]
                if not terms:
                    continue
                terms.sort()
                emitted, nodes = sparse_complete(terms, tables, prime, exponent, k)
                s = len(terms)
                divisor = rank-1 if typ == 'onehot' else 1
                assert emitted <= (s**exponent - s)/divisor + 1e-6
                for variant in (terms, [(1, tuple(0 for _ in range(n)))] + terms):
                    zero, max_rank = prefix_test(variant, tables, prime)
                    truth = all(numeric(variant, tables, states, prime) == 0
                                for states in product(range(len(columns[0])), repeat=n))
                    assert zero == truth == (variant is terms)
                    totals['prefix_tests'] += 1
                    totals['maximum_prefix_rank'] = max(totals['maximum_prefix_rank'], max_rank)
                totals['certificates'] += 1
                totals['corrections'] += emitted
                totals['nodes'] += nodes
    return dict(totals)


def f8mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a & 8:
            a ^= 0b1011
        b >>= 1
    return out


def f8pow(a, k):
    return reduce(f8mul, (a,)*k, 1)


def f8prod(values):
    return reduce(f8mul, values, 1)


def local_compiler():
    assert all(f8pow(a, 7) == 1 for a in range(1, 8))
    empty = ()
    clauses = [empty]
    for width in range(1, 4):
        clauses.extend(product(((0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)), repeat=width))
    probes = 0
    for clause in clauses:
        for w in product(range(2), repeat=3):
            bits = [w[i] ^ neg for i, neg in clause]
            linear = reduce(int.__xor__, (v << i for i, v in enumerate(bits)), 0)
            m = int(not any(bits))
            assert (1 ^ f8pow(linear, 7)) == m and f8mul(m, linear) == 0
            probes += 1
    rng = Random(9217)
    telescopes = 0
    for _ in range(90):
        formula = [rng.choice(clauses) for _ in range(rng.randrange(7))]
        w = tuple(rng.randrange(2) for _ in range(3))
        weights = [reduce(int.__xor__, ((w[j] ^ neg) << i for i, (j, neg) in enumerate(clause)), 0)
                   for clause in formula]
        p = [f8pow(x, 7) for x in weights]
        lhs = 1 ^ f8pow(f8prod(weights), 7)
        rhs = reduce(int.__xor__, (f8mul(1 ^ v, f8prod(p[:i])) for i, v in enumerate(p)), 0)
        assert lhs == rhs == int(0 in weights)
        telescopes += 1
    return probes, telescopes


def cross_checks():
    # No factor common to the two products. Formal affine supports and raw term count.
    support_tests = 0
    for n in range(1, 9):
        a = set(product(('x', 'z'), repeat=n))
        b = set(product(('1', 'bar', 'z'), repeat=n))
        assert a & b == {('z',)*n}
        assert len(a ^ b) == 2**n + 3**n - 2
        support_tests += 1
    # On every small graph evaluate the colors accessible from two bits.
    graph_tests = 0
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [edge for k, edge in enumerate(pairs) if mask >> k & 1]
            for prime in (2, 3):
                q = 4 if prime == 2 else 3
                colorable = any(all(x[i] != x[j] for i, j in edges) for x in product(range(q), repeat=n))
                def passes(w):
                    colors = [w[2*i] + (2 if prime == 2 else 1)*w[2*i+1] for i in range(n)]
                    if prime == 2:
                        return bool(f8prod(colors[i] ^ colors[j] for i, j in edges))
                    return bool(reduce(mul, (colors[i]-colors[j] for i,j in edges), 1) % 3)
                assert any(passes(w) for w in product(range(2), repeat=2*n)) == colorable
                graph_tests += 1
    return support_tests, graph_tests


def poly_add(*parts):
    result = {}
    for part in parts:
        for monomial, coefficient in part.items():
            result[monomial] = result.get(monomial, 0) ^ coefficient
            if not result[monomial]:
                del result[monomial]
    return result


def poly_mul(a, b):
    return poly_add(*({tuple(u+v for u, v in zip(i, j)): f8mul(c, d)}
                      for i, c in a.items() for j, d in b.items()))


def reduce_boolean(poly, n):
    """Return the canonical multilinear part and coefficient of each x_i²+x_i."""
    residual = {}
    sides = [{} for _ in range(n)]
    for monomial, coefficient in poly.items():
        degree = list(monomial)
        for i in range(n):
            while degree[i] >= 2:
                degree[i] -= 2
                sides[i] = poly_add(sides[i], {tuple(degree): coefficient})
                degree[i] += 1
        residual = poly_add(residual, {tuple(degree): coefficient})
    return residual, sides


def formal_f8(sites, formula):
    one = {(0,)*sites: 1}
    variables = [{unit(i, sites): 1} for i in range(sites)]
    boolean = [poly_add(poly_mul(x, x), x) for x in variables]
    weights, forbidden = [], []
    for clause in formula:
        literals = [poly_add(variables[j], one if neg else {}) for j, neg in clause]
        weights.append(poly_add(*(poly_mul({(0,)*sites: 1<<k}, lit) for k, lit in enumerate(literals))))
        forbidden.append(reduce(poly_mul, (poly_add(one, lit) for lit in literals), one))
    def multiple(sides):
        return poly_add(*(poly_mul(b, u) for b, u in zip(boolean, sides)))
    def local_zero(f):
        residual, sides = reduce_boolean(f, sites)
        assert not residual and multiple(sides) == f
        return sides
    g = reduce(poly_mul, weights, one)
    # Construct a source certificate by assigning each Boolean point its first failed clause.
    seed = [{} for _ in formula]
    for word in product(range(2), repeat=sites):
        clause_id = next(k for k,c in enumerate(formula) if not any(word[j]^b for j,b in c))
        point = reduce(poly_mul, (variables[i] if b else poly_add(one, variables[i])
                                  for i,b in enumerate(word)), one)
        seed[clause_id] = poly_add(seed[clause_id], point)
    source_b = local_zero(poly_add(one, *(poly_mul(a,m) for a,m in zip(seed, forbidden))))
    side_g = [poly_mul(g,v) for v in source_b]
    for j,(m,w) in enumerate(zip(forbidden,weights)):
        local = local_zero(poly_mul(m,w))
        outside = reduce(poly_mul, weights[:j]+weights[j+1:], seed[j])
        side_g = [poly_add(u,poly_mul(outside,v)) for u,v in zip(side_g,local)]
    assert multiple(side_g) == g
    source_a = []
    g6 = reduce(poly_mul, [g]*6, one)
    source_b = [poly_mul(g6,v) for v in side_g]
    previous = one
    for m,w in zip(forbidden,weights):
        p = reduce(poly_mul, [w]*7, one)
        local = local_zero(poly_add(one,p,m))
        source_a.append(previous)
        source_b = [poly_add(u,poly_mul(previous,v)) for u,v in zip(source_b,local)]
        previous = poly_mul(previous,p)
    assert poly_add(multiple(source_b),*(poly_mul(m,a) for m,a in zip(forbidden,source_a))) == one


def affine_count(rows, n):
    pivots = {}
    for left, right in rows:
        while left:
            pivot = left.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = left, right
                break
            mask, b = pivots[pivot]
            left, right = left^mask, right^b
        else:
            if right:
                return 0
    return 1 << (n-len(pivots))


def gram_tests():
    tests = 0
    for n in range(3, 10):
        rows = [((1<<v) | (1<<((v+1)%n)), int(v==0)) for v in range(n)]
        flats = []
        for i,(mask,b) in enumerate(rows):
            bits = [j for j in range(n) if mask>>j & 1]
            for word in product(range(2), repeat=len(bits)):
                if sum(word)%2 != b:
                    flats.append((1,rows[:i]+[(1<<j,bit) for j,bit in zip(bits,word)]))
        flats.append((-1,[]))
        for family in (flats,flats[:-1]):
            gram = sum(c*d*affine_count(a+b,n) for c,a in family for d,b in family)
            direct = sum(sum(c for c,flat in family if all((x&m).bit_count()%2==b for m,b in flat))**2
                         for x in range(1<<n))
            assert gram == direct == (0 if family is flats else 1<<n)
            tests += 1
    return tests


def matching_cover_tests():
    probes = 0
    for left, right in ((1,3),(2,3),(2,4),(3,4)):
        edges = list(product(range(left),range(right)))
        cubes = []
        for axis,side in ((0,left),(1,right)):
            sign = 1 if axis == 0 else -1
            for v in range(side):
                neighbors = [i for i,e in enumerate(edges) if e[axis]==v]
                cubes.append((sign,0,sum(1<<i for i in neighbors)))
                for h,i in enumerate(neighbors):
                    for j in neighbors[h+1:]:
                        cubes.append((-sign,(1<<i)|(1<<j),sum(1<<k for k in neighbors[:h])))
        for x in range(1<<len(edges)):
            value = sum(c for c,ones,zeros in cubes if x&ones == ones and not x&zeros)
            assert value == left-right
            probes += 1
    return probes


if __name__ == '__main__':
    print('named-label sparse certificates and independent evaluation tests', test_dictionaries())
    print('F8 clause evaluations and complete formula telescopes', local_compiler())
    print('expanded support checks and graph-product tests', cross_checks())

    formal_f8(1, [((0,0),), ((0,1),)])
    formal_f8(2, [((0,0),(1,0)), ((0,1),), ((1,1),)])
    formal_f8(2, [((0,0),(1,0),(1,0)), ((0,1),), ((1,1),)])
    print('bidirectional formal F8 certificate replays', 3)
    print('direct rational Gram cover tests', gram_tests())

    print('complete bipartite signed-cover assignments', matching_cover_tests())
