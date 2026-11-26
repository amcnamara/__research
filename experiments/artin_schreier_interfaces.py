"""Finite tests of trace reduction, Weil decision and constructive subfield lines."""

from functools import cache
from math import comb, gcd as integer_gcd
from random import Random


def rem(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


class Field:
    def __init__(self, n):
        self.n = n
        self.order = 1 << n
        for mod in range(self.order + 1, 2 * self.order, 2):
            z = 2
            for i in range(1, n + 1):
                square = sum(((z >> j) & 1) << (2 * j) for j in range(n))
                z = rem(square, mod)
                if i <= n // 2 and gcd(z ^ 2, mod) > 1:
                    break
            else:
                if z == 2:
                    self.mod = mod
                    return
        raise AssertionError("missing irreducible polynomial")

    def mul(self, a, b):
        value = 0
        while b:
            if b & 1:
                value ^= a
            b >>= 1
            a <<= 1
            if a & self.order:
                a ^= self.mod
        return value

    @cache
    def power(self, a, n):
        value = 1
        while n:
            if n & 1:
                value = self.mul(value, a)
            a = self.mul(a, a)
            n >>= 1
        return value

    @cache
    def trace(self, a, s=1):
        z = 0
        for _ in range(self.n // s):
            z ^= a
            a = self.power(a, 1 << s)
        return z

    def value(self, poly, x):
        z = 0
        for j, a in poly.items():
            z ^= self.mul(a, self.power(x, j))
        return z

    def normalize(self, poly):
        reduced = {}
        for j, a in poly.items():
            while j and not j & 1:
                j //= 2
                a = self.power(a, self.order // 2)
            reduced[j] = reduced.get(j, 0) ^ a
        return {j: a for j, a in reduced.items() if a}


def add(a, b):
    return {j: a.get(j, 0) ^ b.get(j, 0) for j in a.keys() | b.keys()
            if a.get(j, 0) != b.get(j, 0)}


def combinations(rows):
    result = [{}]
    for row in rows:
        result += [add(z, row) for z in result]
    return result


def random_checks(rng):
    instances = fibers = values = 0
    for n in range(3, 9):
        field = Field(n)
        for _ in range(9):
            rows = [{j: rng.randrange(field.order) for j in range(rng.randint(1, 7) + 1)}
                    for _ in range(rng.randint(1, 3))]
            normalized = [field.normalize(row) for row in rows]
            sums = combinations([{j: a for j, a in row.items() if j}
                                 for row in normalized])
            if not all(sums[1:]):
                continue
            bound = sum(max(row) - 1 for row in sums[1:])
            counts = [0] * (1 << len(rows))
            for x in range(field.order):
                bits = [field.trace(field.value(row, x)) for row in rows]
                assert bits == [field.trace(field.value(row, x)) for row in normalized]
                counts[sum(b << j for j, b in enumerate(bits))] += 1
                values += 1
            for count in counts:
                assert (count * len(counts) - field.order) ** 2 <= field.order * bound ** 2
                if field.order > bound ** 2:
                    assert count > 0
                fibers += 1
            instances += 1
        for x in range(field.order):
            assert field.trace(field.power(x, 3)) == field.trace(field.power(x, 1 + field.order // 2))
    return instances, fibers, values


def tower_line(field, s, rows):
    qk = 1 << s
    subfield = [x for x in range(field.order) if field.power(x, qk) == x]
    combos = combinations(rows)[1:]
    leads = [(max(row), row[max(row)]) for row in combos]
    assert len(subfield) == qk
    assert qk > sum(d - 1 for d, _ in leads) ** 2 and qk > sum(d for d, _ in leads)
    # Keep each affine form nonzero in the remaining K coordinates.
    forms = [[field.trace(field.mul(a, 1 << j), s) for j in range(field.n)]
             for _, a in leads]
    partial = [0] * len(leads)
    u = 0
    for j in range(field.n):
        choice = next(z for z in subfield
                      if all(partial[h] ^ field.mul(z, form[j]) or any(form[j + 1:])
                             for h, form in enumerate(forms)))
        u ^= field.mul(choice, 1 << j)
        partial = [v ^ field.mul(choice, f[j]) for v, f in zip(partial, forms)]
    assert all(partial)
    for z in subfield:
        t = 1 ^ field.mul(z, u)
        if all(field.trace(field.mul(a, field.power(t, d)), s) for d, a in leads):
            break
    else:
        raise AssertionError("simultaneous nonvanishing failed")
    outputs = {}
    trace_one = next(a for a in range(field.order) if field.trace(a) == 1)
    private = {field.mul(y, y) ^ y: y for y in range(field.order)}
    for y in subfield:
        x = field.mul(t, y)
        out = 0
        for i, row in enumerate(rows):
            value = field.value(row, x)
            bit = field.trace(value)
            out |= bit << i
            rhs = value ^ (trace_one if bit else 0)
            root = private[rhs]
            assert field.mul(root, root) ^ root == rhs
        outputs[out] = x
    assert len(outputs) == 1 << len(rows)
    return len(outputs)


def clause_check(rng):
    field = Field(6)
    trace_one = next(a for a in range(field.order) if field.trace(a))
    coordinate = [next(a for a in range(field.order) if
                       all(field.trace(field.mul(a, 1 << h)) == (h == i)
                           for h in range(field.n))) for i in range(field.n)]
    tested = 0
    for _ in range(16):
        literals = [(rng.randrange(field.n), rng.randrange(2)) for _ in range(3)]
        terms = {0: trace_one}
        for vertex, positive in literals:
            # A positive literal is false at zero.
            linear = {1 << j: field.power(coordinate[vertex], 1 << j) for j in range(field.n)}
            if positive:
                linear[0] = 1
            expanded = {}
            for a, ca in terms.items():
                for b, cb in linear.items():
                    expanded[a + b] = expanded.get(a + b, 0) ^ field.mul(ca, cb)
            terms = expanded
        for x in range(field.order):
            violation = int(all((x >> v & 1) != sign for v, sign in literals))
            assert field.trace(field.value(terms, x)) == violation
            tested += 1
    return tested


def specialize(field, row, z):
    next_row = {}
    for powers, value in row.items():
        rest = powers[1:]
        next_row[rest] = next_row.get(rest, 0) ^ field.mul(value, field.power(z, powers[0]))
    return {p: a for p, a in next_row.items() if a}


def choose_nonzeros(field, rows, m):
    choices = []
    for _ in range(m):
        for z in range(field.order):
            specialized = [specialize(field, p, z) for p in rows]
            if all(specialized):
                rows = specialized
                choices.append(z)
                break
        else:
            raise AssertionError("a common nonzero specialization was promised")
    return choices


def evaluate_multi(field, row, coordinates):
    for coordinate in coordinates:
        row = specialize(field, row, coordinate)
    return row.get((), 0)


def derivative(poly, j):
    return {powers[:j] + (powers[j] - 1,) + powers[j + 1:]: a
            for powers, a in poly.items() if powers[j] & 1}


def mixed_checks(rng):
    field = Field(8)
    cases = line_targets = 0
    m = 3
    for _ in range(12):
        # Include a non-square top of even degree, a quadratic fold at d=2,
        # and an odd top in distinct tests.
        degrees = [(3, 1, 0), (1, 1, 0)] if cases % 2 else [(2, 1, 0), (1, 1, 0)]
        rows = [{degrees[i]: rng.randrange(1, field.order),
                 (0, 0, 1): rng.randrange(1, field.order)} for i in range(2)]
        comps = combinations(rows)[1:]
        conditions, details = [], []
        for row in comps:
            d = max(sum(p) for p in row)
            top = {p: a for p, a in row.items() if sum(p) == d}
            prev = {p: a for p, a in row.items() if sum(p) == d - 1}
            partials = [derivative(top, j) for j in range(m)]
            conditions.append(top if d & 1 else next(p for p in partials if p))
            details.append((d, top, prev, partials))
        v = choose_nonzeros(field, conditions, m)
        affine = []
        for d, top, prev, diffs in details:
            if d & 1:
                continue
            row = {(0,) * m: evaluate_multi(field, prev, v)}
            if d == 2:
                row[(0,) * m] ^= field.power(evaluate_multi(field, top, v), field.order // 2)
            row.update({tuple(int(j == h) for h in range(m)): evaluate_multi(field, poly, v)
                        for j, poly in enumerate(diffs)})
            affine.append({p: a for p, a in row.items() if a})
        a = choose_nonzeros(field, affine, m)
        outputs = set()
        for y in range(field.order):
            x = [a0 ^ field.mul(v0, y) for a0, v0 in zip(a, v)]
            outputs.add(sum(field.trace(evaluate_multi(field, row, x)) << j
                            for j, row in enumerate(rows)))
        assert outputs == set(range(1 << len(rows)))
        line_targets += len(outputs)
        cases += 1
    return cases, line_targets


def first_generator(field):
    size = field.order - 1
    ds = [p for p in range(2, size + 1) if size % p == 0 and
          all(p % d for d in range(2, int(p ** .5) + 1))]
    return next(g for g in range(1, field.order)
                if all(field.power(g, size // p) != 1 for p in ds))


def ring_product(field, a, b):
    result = {}
    for i, x in a.items():
        for j, y in b.items():
            h = (i + j) % (field.order - 1)
            result[h] = result.get(h, 0) ^ field.mul(x, y)
    return {h: x for h, x in result.items() if x}


def power_and_flats(rng):
    power_count = flats = 0
    for n in range(3, 9):
        field = Field(n)
        g = first_generator(field)
        for _ in range(9):
            rank = rng.randrange(1, 4)
            rows = [{rng.randrange(1, 10 * field.order, 2): rng.randrange(1, field.order)
                     for _ in range(rng.randrange(1, 4))} for _ in range(rank)]
            truth = [sum(field.trace(field.value(p, x)) << i for i, p in enumerate(rows))
                     for x in range(field.order)]
            characters = []
            for row in rows:
                tr = {}
                for e, coeff in row.items():
                    for j in range(n):
                        h = ((e << j) % (field.order - 1))
                        tr[h] = tr.get(h, 0) ^ field.power(coeff, 1 << j)
                characters.append(tr)
            for b in range(1 << rank):
                indicator = {0: 1}
                for i, tracepoly in enumerate(characters):
                    term = dict(tracepoly)
                    term[0] = term.get(0, 0) ^ 1 ^ ((b >> i) & 1)
                    indicator = ring_product(field, indicator, term)
                observed = any(truth[field.power(g, j)] == b for j in range(len(indicator)))
                assert observed == (b in truth[1:])
                power_count += 1
        for _ in range(16):
            row = {3: rng.randrange(1, field.order), 1: rng.randrange(field.order)}
            shift = rng.randrange(field.order)
            directions = rng.sample(range(n), rng.randint(0, n))
            flat = [shift]
            for j in directions:
                flat += [u ^ (1 << j) for u in flat]
            observed = sum((-1) ** field.trace(field.value(row, x)) for x in flat)
            assert observed ** 2 <= (max(row) - 1) ** 2 * field.order
            flats += 1
        # Compose the rank-one parametrizations, testing sequential pullback.
        constraints = list(range(1, min(field.order, 8), 2))
        psi = list(range(field.order))
        for coeff in constraints:
            if not any(field.trace(field.mul(coeff, x)) for x in psi):
                continue
            dual = next(c for c in range(1, field.order)
                        if all(field.trace(field.mul(c, 1 << j)) ==
                               field.trace(field.mul(coeff, psi[1 << j])) for j in range(n)))
            inverse = field.power(dual, field.order - 2)
            psi = [psi[field.mul(inverse, field.mul(y, y) ^ y)] for y in range(field.order)]
        assert set(psi) == {x for x in range(field.order)
                            if all(not field.trace(field.mul(c, x)) for c in constraints)}
    return power_count, flats


def coord_checks():
    tested = 0
    for n in (5, 7):
        field = Field(n)
        theta = 2
        d = (1 << (n.bit_length() - 1)) - 1
        assert integer_gcd(d, field.order - 1) == 1
        inv = pow(d, -1, field.order - 1)
        for r in (1, 2, 3):
            rows = [field.power(theta, i) for i in range(r)]
            for tag in range(1 << r):
                indicator = {0: 1}
                for i, c in enumerate(rows):
                    term = {0: 1 ^ ((tag >> i) & 1)}
                    for j in range(n):
                        e = (d << j) % (field.order - 1)
                        term[e] = term.get(e, 0) ^ field.power(c, 1 << j)
                    indicator = ring_product(field, indicator, term)
                assert len(indicator) >= comb(n, r)
                y = next(t for t in range(field.order) if
                         sum(field.trace(field.mul(c, t)) << i for i, c in enumerate(rows)) == tag)
                x = field.power(y, inv)
                assert field.power(x, d) == y
                tested += 1
    return tested


def mixed_vandermonde(rng):
    from itertools import product
    field = Field(3)
    g = first_generator(field)
    q = field.order
    m = 3
    canonical = lambda a: 1 + (a - 1) % (q - 1) if a else 0
    queries = 0
    for _ in range(8):
        rows = [{tuple(rng.randrange(20) for _ in range(m)): rng.randrange(1, q)
                 for h in range(rng.randrange(1, 4))} for i in range(2)]
        truth = {sum(field.trace(evaluate_multi(field, row, xs)) << i
                     for i, row in enumerate(rows)) for xs in product(range(q), repeat=m)}
        for target in range(4):
            indicator = {(0,) * m: 1}
            for i, row in enumerate(rows):
                char = {(0,) * m: 1 ^ ((target >> i) & 1)}
                for e, c in row.items():
                    for j in range(field.n):
                        k = tuple(canonical(v << j) for v in e)
                        char[k] = char.get(k, 0) ^ field.power(c, 1 << j)
                temp = {}
                for a, ca in indicator.items():
                    for b, cb in char.items():
                        ab = tuple(canonical(ai + bi) for ai, bi in zip(a, b))
                        temp[ab] = temp.get(ab, 0) ^ field.mul(ca, cb)
                indicator = {e: c for e, c in temp.items() if c}
            assert bool(indicator) == (target in truth)
            xs = []
            while indicator and len(xs) < m:
                tail = next(iter(indicator))[1:]
                head = {e[0]: c for e, c in indicator.items() if e[1:] == tail}
                candidates = [0] + [field.power(g, j) for j in range(len(head))]
                value = next(v for v in candidates if field.value(head, v))
                xs.append(value)
                indicator = specialize(field, indicator, value)
                assert indicator
            if xs:
                assert sum(field.trace(evaluate_multi(field, row, xs)) << i
                           for i, row in enumerate(rows)) == target
            queries += 1
    return queries


def main():
    rng = Random(2501948)
    instances, fibers, values = random_checks(rng)
    targets = lines = 0
    for n, s, r in ((8, 4, 1), (12, 6, 2)):
        field = Field(n)
        for _ in range(10):
            coeff = rng.sample(range(1, field.order), r)
            rows = [{3: a, 1: rng.randrange(1, field.order)} for a in coeff]
            targets += tower_line(field, s, rows)
            lines += 1
    checked_clauses = clause_check(rng)
    mixed, mt = mixed_checks(rng)
    powers, flats = power_and_flats(rng)
    coordinates = coord_checks()
    mixed_power = mixed_vandermonde(rng)
    print(f"{instances} independent systems, {fibers} Fourier-count bounds, "
          f"{values} full-field reduction checks, {lines} constructed lines, "
          f"{targets} realized line targets with private witnesses, "
          f"{checked_clauses} sparse-clause boundary evaluations, "
          f"{mixed} mixed lines realizing {mt} target fibers, "
          f"{powers} sparse Vandermonde cases, {flats} affine Weil bounds, "
          f"{coordinates} power-coordinate frequency lower bounds and witnesses, "
          f"{mixed_power} multivariate sparse witness decisions")


if __name__ == '__main__':
    main()
