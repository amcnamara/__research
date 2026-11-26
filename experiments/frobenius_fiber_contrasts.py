"""Check projected product counts, hidden selectors, Gold masks and affine witnesses."""
from collections import Counter
from itertools import combinations, product
from random import Random
from functools import reduce
from operator import xor

from artin_schreier_interfaces import Field
from semilinear_shift_grouping import (
    Formula, bits, compose, independent, inverse, kernel, linear, parse, random_basis, solver,
)
from truncated_reciprocal_groups import sparse_positions


def parity(word):
    return word.bit_count() & 1


def span(basis):
    return [linear(basis, word) for word in range(1 << len(basis))]


def project(rows, word):
    return sum(parity(row & word) << j for j, row in enumerate(rows))


def samples(n):
    unit = [1 << i for i in range(n)]
    return unit + [a ^ b for a, b in combinations(unit, 2)]


def gauss_sum(n, quadratic):
    constant = quadratic(0)
    def value(word):
        return quadratic(word) ^ constant
    def polar(a, b):
        return value(a ^ b) ^ value(a) ^ value(b)
    basis = [1 << i for i in range(n)]
    factor = (-1) ** constant
    while basis:
        pivot = next(((a, b) for a, b in combinations(basis, 2) if polar(a, b)), None)
        if pivot is None:
            return 0 if any(value(v) for v in basis) else factor << len(basis)
        a, b = pivot
        factor *= -2 if value(a) and value(b) else 2
        basis = [v ^ (a if polar(b, v) else 0) ^ (b if polar(a, v) else 0)
                 for v in basis if v not in pivot]
    return factor


def raw_formula(h, W, target, xbasis, ybasis, field, A, B, rng):
    formula = Formula()
    xs = [formula.var() for _ in range(h)]
    ys = [formula.var() for _ in range(h)]
    values = [(v, A(x)) for v, x in zip(xs, xbasis)] + [(v, B(y)) for v, y in zip(ys, ybasis)]
    for x, xv in zip(xs, xbasis):
        for y, yv in zip(ys, ybasis):
            values.append((formula.conjunction(x, y), field.mul(xv, yv)))
    for j, lam in enumerate(W):
        formula.parity([v for v, word in values if field.trace(field.mul(lam, word))], target >> j & 1)
    names = list(range(1, formula.count + 1))
    rng.shuffle(names)
    formula.clauses = {tuple(sorted(names[abs(v)-1] * (1 if v > 0 else -1) for v in row))
                       for row in formula.clauses}
    return formula


def field_algebra(slices, h):
    unit = tuple(1 << i for i in range(h))
    pack = lambda matrix: sum(c << (h*i) for i, c in enumerate(matrix))
    unpack = lambda value: tuple((value >> (h*i)) & ((1 << h)-1) for i in range(h))
    if solver([pack(s) for s in slices])[1] or solver(slices[0])[1]:
        return False
    generators = [compose(inverse(slices[0]), s) for s in slices]
    basis = [pack(unit)]
    while True:
        closure = independent(basis + [pack(compose(unpack(c), g)) for c in basis for g in generators])
        if len(closure) == len(basis):
            break
        basis = closure
    mats = list(map(unpack, basis))
    if any(compose(c, d) != compose(d, c) for c, d in combinations(mats, 2)):
        return False
    squares = [pack(compose(c, c)) for c in mats]
    return not solver(squares)[1] and len(solver([s ^ c for s, c in zip(squares, basis)])[1]) == 1


def raw_count(formula):
    (sites, h, tensors, helpers), _ = parse(formula, projected=True)
    assert sites == 2 and len(tensors) == 1
    T, left, right, target = next(iter(tensors.values()))
    n = max(v.bit_length() for row in T for v in row)
    for table, a, b in [(T, left, right), (list(zip(*T)), right, left)]:
        def M(z):
            return tuple(sum(parity(z & table[i][j]) << i for i in range(h)) for j in range(h))
        if not field_algebra([M(1 << k) for k in range(n)], h):
            continue
        pts = samples(n)
        layouts = [(component, mask) for component in range(h) for mask in [0] + [1 << k for k in range(n)]]
        columns = [sum(linear(M(z), 1 << component) << (h*row) for row, z in enumerate(pts)
                       if mask == 0 or z & mask) for component, mask in layouts]
        rhs = sum(project(a, z) << (h*row) for row, z in enumerate(pts))
        coeff = solver(columns)[0](rhs)
        if coeff is None:
            continue
        def phase(z):
            active = (1 << layouts[i][0] for i in bits(coeff) if layouts[i][1] == 0 or z & layouts[i][1])
            c = reduce(xor, active, 0)
            return parity(c & project(b, z)) ^ parity(target & z)
        return ((1 << h)-1+gauss_sum(n, phase)) << (h-n+helpers)
    return None


def product_checks(rng):
    cases = raw = rows_checked = 0
    for h in (3, 4, 5):
        field = Field(h)
        pin = lambda lam, x: field.trace(field.mul(lam, x))
        for j in (1, 2):
            for n in range(1, h+1):
                W = random_basis(h, rng)[:n]
                forms = [rng.randrange(1 << h) for _ in range(h)]
                B = lambda y: linear(forms, y)
                A = lambda x: field.power(x, 1 << ((h-j) % h))
                def row_bits(y, x):
                    val = field.mul(x, y) ^ A(x) ^ B(y)
                    return sum(pin(lam, val) << i for i, lam in enumerate(W))
                counts = Counter()
                for y in range(1 << h):
                    actual = {row_bits(y, x) for x in range(1 << h)}
                    annihilators = [z for z, lam in enumerate(span(W)) if z and field.power(lam, (1 << j)-1) == y]
                    expected = {t for t in range(1 << n) if all(parity(z & t) == pin(linear(W, z), B(y))
                                                                  for z in annihilators)}
                    assert actual == expected
                    rows_checked += 1
                    counts.update(row_bits(y, x) for x in range(1 << h))
                for t in range(1 << n):
                    def phase(z):
                        lam = linear(W, z)
                        return pin(lam, B(field.power(lam, (1 << j)-1))) ^ parity(t & z)
                    gap = sum((-1) ** phase(z) for z in range(1 << n))
                    assert counts[t] == ((1 << h)-1+gap) << (h-n)
                    if j == 1:
                        assert gauss_sum(n, phase) == gap
                    cases += 1
                if j == 1:
                    t = rng.randrange(1 << n)
                    cnf = raw_formula(h, W, t, random_basis(h, rng), random_basis(h, rng), field, A, B, rng)
                    assert raw_count(cnf) == counts[t]
                    raw += 1
    return cases, raw, rows_checked


def cube(word):
    squares = [2*i for i in bits(word)]
    return reduce(xor, (word << j for j in squares), 0)


def compiler_checks():
    circuits = [(1, []), (1, [(0,)]), (2, [(0, 1)]), (1, [(0,), (0, 1)]),
                (2, [(0, 1), (2,)]), (2, [(0,), (1,), (2, 3)]),
                (2, [(0, 1), (0,), (2, 3)]), (3, [(0, 1), (0, 2), (3, 4)])]
    counts = []
    tested = 0
    for inputs, gates in circuits:
        loc, markers, outputs, _ = sparse_positions(inputs, gates)
        fixed = sum(1 << v for v in markers)
        population = 0
        for u in range(1 << len(loc)):
            word = fixed | sum(1 << loc[i] for i in bits(u))
            residual = cube(word) ^ cube(fixed)
            hits = all((residual >> k) & 1 == (len(gate) == 1) for gate, k in zip(gates, outputs))
            correct = True
            for z, gate in enumerate(gates, inputs):
                val = (u >> gate[0]) & 1
                val = val ^ 1 if len(gate) == 1 else val & (u >> gate[1])
                correct &= val == ((u >> z) & 1)
            assert hits == correct
            population += hits and bool(u & (1 << (len(loc)-1)))
            tested += 1
        counts.append(population)
    return counts, tested


def veronese_checks(rng):
    verified = 0
    for n in range(2, 9):
        s = [sum(1 << (2*j) for j in bits(i)) for i in range(n)]
        exps = [[2*x+y for y in s] for x in s]
        assert len({e for row in exps for e in row}) == n*n
        monomials = [combo for size in (1, 2, 3) for combo in combinations(range(n), size)]
        for _ in range(5):
            selected = [combo for combo in monomials if rng.randrange(2)]
            masks = [0]*n
            for term in selected:
                k = term[0]
                i, j = (term[-1], term[-1]) if len(term) < 3 else term[1:]
                masks[k] ^= 1 << exps[i][j]
            for z in range(1 << n):
                value = cube(sum(1 << s[i] for i in bits(z)))
                actual = sum(parity(value & masks[i]) for i in bits(z)) % 2
                expected = sum(all(z & (1 << i) for i in term) for term in selected) % 2
                assert actual == expected
                verified += 1
    return verified


def affine_section(field, basis, x0, rows):
    zero = project(rows, field.power(x0, 3))
    D = lambda v: project(rows, field.power(x0 ^ v, 3)) ^ zero
    chosen, images = [], []
    for step in range(len(rows)):
        def column(v):
            return sum((D(v ^ w) ^ D(v) ^ D(w)) << (i*len(rows)) for i, w in enumerate(chosen))
        complement = [linear(basis, c) for c in solver([column(v) for v in basis])[1]]
        lift = solver(images)[0]
        candidate = next((v for index in samples(len(complement))
                          if lift(D(v := linear(complement, index))) is None), None)
        if candidate is None:
            return None
        chosen.append(candidate)
        images.append(D(candidate))
    return [x0 ^ linear(chosen, linear(inverse(images), y ^ zero)) for y in range(1 << len(rows))]


def section_checks(rng):
    successes = guaranteed = checked = 0
    for h in (3, 5, 7, 9):
        field = Field(h)
        for _ in range(60):
            a = rng.randrange(h)
            b = rng.randrange(1, min(4, h)+1)
            U = random_basis(h, rng)[:h-a]
            rows = random_basis(h, rng)[:b]
            x0 = rng.randrange(1 << h)
            counts = Counter(project(rows, field.power(x ^ x0, 3)) for x in span(U))
            for t in range(1 << b):
                assert abs((counts[t] << b) - (1 << (h-a))) <= ((1 << b)-1) << ((h+1)//2)
                checked += 1
            section = affine_section(field, U, x0, rows)
            if h-a-b*(b-1) > (h+1)//2:
                assert section is not None
                guaranteed += 1
            if section is not None:
                assert all(project(rows, field.power(x, 3)) == y for y, x in enumerate(section))
                assert all(solver(U)[0](x ^ x0) is not None for x in section)
                successes += 1
    return successes, guaranteed, checked


if __name__ == '__main__':
    field = Field(3)
    assert [field.power(x, 3) for x in range(8)] == [0, 1, 3, 4, 5, 6, 7, 2]
    for x, y in product((0, 1), repeat=2):
        gate = field.power(3*x+4*y, 3)
        assert (gate >> 1) & 1 == (x & y) and (gate >> 2) & 1 == (x ^ y)
        assert field.power(3*x+4, 3) & 1 == 1-x and field.power(2*x, 3) == 3*x
    rng = Random(204247)
    print('projected counts, raw selectors, row spaces', product_checks(rng))
    print('coordinate compiler', compiler_checks())
    print('cubic phase evaluations', veronese_checks(rng))
    print('affine right inverses, forced successes, density tests', section_checks(rng))
