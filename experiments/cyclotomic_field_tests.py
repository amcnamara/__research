"""Check relative cubic embeddings and field coordinates on actual CE prime prefixes."""

from itertools import combinations, product, takewhile
from math import lcm

from cyclic_euler_norms import Field, bits, order, primes
from cyclic_quotient_descent import binpow, field_eval, irreducible


def degree_field(d):
    modulus = next((1 << d) | i for i in range(1, 1 << d, 2) if irreducible((1 << d) | i))
    return Field(modulus)


def power(f, a, k):
    return binpow(a, k, 1, f.mul)


def test_phases():
    sites = [7, 79, 103]
    for p in sites:
        d = order(p)
        f = degree_field(d)
        for divisor in (7, p):
            h = next(y for x in range(2, f.q)
                     if (y := power(f, x, (f.q - 1) // divisor)) != 1)
            assert power(f, h, divisor) == 1
            if divisor == 7:
                root = next(power(f, h, j) for j in range(1, 7)
                            if field_eval(f, 0b1011, power(f, h, j)) == 0)
                assert power(f, root, 8) == root
    cubic = Field(0b1011)
    orbit = [power(cubic, 2, 1 << k) for k in range(3)]
    tests = 0
    for truth_table in range(16):
        trace = 0
        has_value = False
        for a, b, c in product(orbit, repeat=3):
            indicators = [[1 ^ power(cubic, elem ^ power(cubic, a, 1 << j), 7)
                           for j in range(3)] for elem in (b, c)]
            assert all(sum(row) == 1 for row in indicators)
            domain = all(row[0] ^ row[1] for row in indicators)
            index = indicators[0][1] + 2 * indicators[1][1]
            value = domain and bool(truth_table & (1 << index))
            # Three geometric values for the reference. Each other restriction
            # from an original field to F8 has the same odd fiber size.
            has_value |= value
            trace ^= value
            tests += 1
        assert has_value == bool(truth_table)
        assert trace == truth_table.bit_count() % 2
    return tests


def factors(n):
    parts = set()
    i = 2
    while i * i <= n:
        if n % i == 0:
            parts.add(i)
            while n % i == 0:
                n //= i
        i += 1
    if n > 1:
        parts.add(n)
    return parts


def prefix_table(bound):
    ps = list(p for p in takewhile(lambda p: p <= bound, primes()) if p % 8 == 7)
    giant = {}
    full = 1
    for p in ps:
        d = order(p)
        full = lcm(full, d)
        for q in factors(p - 1):
            if q ** 20 > bound ** 11:
                if d % q:
                    assert d ** 20 < bound ** 9
                else:
                    giant[q] = giant.get(q, 0) + 1
                    assert giant[q] <= bound // q
    return len(ps), len(giant), full.bit_length()


def product_polynomials(a, b):
    result = set()
    for u in a:
        for v in b:
            term = tuple(x + y for x, y in zip(u, v))
            result.symmetric_difference_update([term])
    return result


def sat_polynomial(clauses):
    zero = (0, 0, 0)
    poly = {zero}
    for clause in clauses:
        failed = {zero}
        for lit in clause:
            unit = tuple(int(i + 1 == abs(lit)) for i in range(3))
            factor = {unit} if lit < 0 else {zero, unit}
            failed = product_polynomials(failed, factor)
        poly = product_polynomials(poly, failed ^ {zero})
    return poly


def trace(f, x):
    result = 0
    for _ in range(f.q.bit_length() - 1):
        result ^= x
        x = f.mul(x, x)
    assert result in (0, 1)
    return result


def dual_multiplier(f, use_trace):
    dimension = f.q.bit_length() - 1
    outputs = [trace(f, 1 << i) if use_trace else int(i == 0) for i in range(dimension)]
    def output(x):
        return sum(outputs[i] for i in bits(x)) % 2
    pivots = {}
    for i in range(dimension):
        rhs = sum(output(f.mul(1 << i, 1 << j)) << j for j in range(dimension))
        coeff = 1 << i
        while rhs and rhs.bit_length() in pivots:
            row, owner = pivots[rhs.bit_length()]
            rhs ^= row
            coeff ^= owner
        assert rhs
        pivots[rhs.bit_length()] = rhs, coeff
    target = 0b1110
    solution = 0
    while target:
        row, source = pivots[target.bit_length()]
        target ^= row
        solution ^= source
    return solution, output


def test_coordinates():
    # The prefix through 71 already has different maximal powers 5, 7 and 11.
    degrees = [5, 7, 11]
    assert lcm(*(order(p) for p in (7, 23, 31, 47, 71))) == 3 * 5 * 7 * 11 * 23
    fields = [degree_field(d) for d in degrees]
    clauses = [(1,), (-1,), (2, 3), (-2, 1), (-3, 2), (3,)]
    data = [(f, dual_multiplier(f, tr)) for tr in (False, True) for f in fields]
    tests = 0
    for length in range(1, 4):
        for rowset in combinations(clauses, length):
            poly = sat_polynomial(rowset)
            assert poly and all(max(a) <= 3 for a in poly)
            goal = sum(all(any(x[abs(i) - 1] == (i > 0) for i in row) for row in rowset)
                       for x in product(range(2), repeat=3)) % 2
            for row_data in (data[:3], data[3:]):
                coordinates = set()
                for term in poly:
                    local = [list(bits(f.mul(u, 1 << e))) for (f, (u, _)), e in zip(row_data, term)]
                    coordinates.symmetric_difference_update(product(*local))
                assert coordinates
                actual = sum(all(fn(1 << e) for (_, (_, fn)), e in zip(row_data, term))
                             for term in coordinates) % 2
                assert actual == goal
                tests += 1
    return tests


if __name__ == "__main__":
    print(f"{test_phases()} relative-phase assignments on original field sectors; "
          f"{test_coordinates()} nonzero normalized-field coefficient/trace tests")
    for bound in (1000, 3000, 10000):
        print(f"Prefix to {bound}: sites, distinct large factors, lcm bits {prefix_table(bound)}")
