"""Exact signed Pfaffian controls for old-spin words and rare evidence."""

from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import prod


def pfaffian(matrix, indices=None):
    if indices is None:
        indices = tuple(range(len(matrix)))

    @lru_cache(None)
    def visit(vertices):
        if not vertices:
            return 1
        if len(vertices) % 2:
            return 0
        a = vertices[0]
        return sum((-1) ** (j - 1) * matrix[a][vertices[j]]
                   * visit(vertices[1:j] + vertices[j+1:])
                   for j in range(1, len(vertices)) if matrix[a][vertices[j]])
    return visit(indices)


def determinant(matrix):
    a = [[Fraction(value) for value in row] for row in matrix]
    det = 1
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[pivot], a[i] = a[i], a[pivot]
            det = -det
        v = a[i][i]
        det *= v
        for j in range(i + 1, len(a)):
            ratio = a[j][i] / v
            for k in range(i + 1, len(a)):
                a[j][k] -= ratio * a[i][k]
    return det


def matrix(n, entry):
    return [[entry(i, j) if i < j else -entry(j, i) if i > j else 0
             for j in range(n)] for i in range(n)]


def norm(k):
    return determinant([[v + int(i == j) for j, v in enumerate(row)] for i, row in enumerate(k)])


def walsh_polynomial(k, signs):
    return sum(pfaffian(k, cols) * prod(signs[i] for i in cols)
               for size in range(0, len(k)+1, 2) for cols in combinations(range(len(k)), size))


def twist_pfaffian(cap, b):
    def entry(i, j):
        return cap[i][j] - (-1) ** (i + j) * b[i][j]
    return pfaffian(matrix(len(cap), entry))


def single_pf(k, signs):
    n = len(k)
    size = n + n % 2
    b = matrix(size, lambda i, j: signs[i] * signs[j] * k[i][j] if j < n else 0)
    return twist_pfaffian(matrix(size, lambda i, j: 1), b)


def numerator(k, pins, prefix):
    n = len(k)
    mirror = lambda i: 2*n - 1 - i
    def site(i):
        return min(i, mirror(i))
    extras = [j for j in pins if j >= prefix]
    copies = extras + [mirror(j) for j in extras]
    total = 0
    for bits in product((0, 1), repeat=len(copies)):
        forced = dict(zip(copies, bits))
        def kernel(i, j):
            if forced.get(i) == 0 or forced.get(j) == 0:
                return 0
            if j < n:
                return k[i][j]
            if i >= n:
                return k[site(j)][site(i)]
            return 0
        def cap(i, j):
            if forced.get(i) == 1 or forced.get(j) == 1:
                return 0
            a, b = site(i), site(j)
            if a in pins and b in pins:
                return pins[a] * pins[b]
            if a == b:
                return (-1) ** sum(i < idx < j and not occupied
                                   for idx, occupied in forced.items())
            return 0
        total += twist_pfaffian(matrix(2*n, cap), matrix(2*n, kernel))
    return total


def check_masses():
    checks = single = 0
    for n in range(1, 7):
        for kind in range(2):
            k = matrix(n, (lambda i, j: (-1) ** (i+j)) if kind == 0 else
                       (lambda i, j: ((i+1)*(j+3) + 2*j) % 5 - 2))
            words = list(product((1, -1), repeat=n))
            amplitudes = {}
            for w in words:
                amplitudes[w] = walsh_polynomial(k, w)
                assert single_pf(k, w) == amplitudes[w]
                single += 1
            assert sum(v*v for v in amplitudes.values()) == 2**n * norm(k)
            for prefix in range(n+1):
                for extra_count in range(min(2, n-prefix)+1):
                    for extra in combinations(range(prefix, n), extra_count):
                        sites = list(range(prefix)) + list(extra)
                        # Test every pattern on small sets, plus two full-length rare/zero prefixes.
                        samples = (product((1, -1), repeat=len(sites)) if len(sites) <= 3 else
                                   [tuple((-1) ** j for j in sites), (1,)*len(sites)])
                        for signs in samples:
                            pins = dict(zip(sites, signs))
                            direct = sum(a*a for w, a in amplitudes.items()
                                         if all(w[i] == s for i, s in pins.items()))
                            assert direct == numerator(k, pins, prefix) * 2**(n-len(pins))
                            checks += 1
    return checks, single


def check_crossings():
    constraints = 0
    for k, h in product((-3, -1, 0, 1, 2, 3), repeat=2):
        denominator = 4 * (1 + k*k) * (1 + h*h)
        masses = {(u, v): (1 + k*u + h*v - k*h*u*v)**2 for u, v in product((1, -1), repeat=2)}
        assert sum(masses.values()) == denominator
        assert 2 * max(masses.values()) <= denominator
        first = sum(u * mass for (u, v), mass in masses.items())
        second = sum(v * mass for (u, v), mass in masses.items())
        assert first == 8*k*(1-h*h) and second == 8*h*(1-k*k)
        assert abs(first) + abs(second) <= denominator
        constraints += 4
    return constraints


def padded_columns(signs):
    columns = []
    def add(entries):
        column = [0] * 7
        column[6] = 1
        for site, value in entries.items():
            column[site] = value
        columns.append(column)
    source = [-signs[0], -signs[1], signs[2]]
    for direction in (1, -1):
        add({i: direction * value for i, value in enumerate(source)})
    for aux, (i, j) in enumerate(combinations(range(3), 2), 3):
        for direction in (1, -1):
            add({i: direction, j: -source[i]*source[j]*direction, aux: 1})
    return columns


def walsh_in_place(amplitudes, size):
    for i in range(size):
        step = 1 << i
        for start in range(0, len(amplitudes), 2*step):
            for offset in range(step):
                left, right = start+offset, start+offset+step
                a, b = amplitudes[left], amplitudes[right]
                amplitudes[left], amplitudes[right] = a+b, a-b


def check_padded():
    gram_checks = 0
    for signs in product((1, -1), repeat=3):
        columns = padded_columns(signs)
        for i in range(3):
            for j in range(7):
                observed = sum(c[i] * c[j] for c in columns)
                assert observed == (6 if i == j else 0)
                gram_checks += 1
    columns = padded_columns((-1, 1, -1))
    public, size = 7, 15
    @lru_cache(None)
    def coeff(mask):
        if not mask:
            return 1
        public_bits = mask & ((1 << public) - 1)
        helpers = mask >> public
        if public_bits.bit_count() != helpers.bit_count():
            return 0
        i = (public_bits & -public_bits).bit_length() - 1
        return sum((-1) ** ((mask >> (i+1) & ((1 << (public+j-i-1))-1)).bit_count())
                   * column[i] * coeff(mask ^ (1 << i) ^ (1 << (public+j)))
                   for j, column in enumerate(columns) if helpers >> j & 1 and column[i])

    amplitudes = [coeff(mask) for mask in range(1 << size)]
    walsh_in_place(amplitudes, size)
    old_mass = [0] * 8
    for outcome, amplitude in enumerate(amplitudes):
        old_mass[outcome & 7] += amplitude**2
    assert min(old_mass) > 0 and len(set(old_mass)) == 1
    return gram_checks, len(amplitudes)


def check_rank_domination():
    n = 4
    diagonal = (1, 1, 2, 3)
    d = [[diagonal[i] * (i == j) for j in range(n)] for i in range(n)]
    eps = Fraction(1, 4)
    checked = 0
    for direction in ((1, -1, 2, 3), (0, 1, 1, -1), (1, 0, 0, 0)):
        maximum = sum(Fraction(v*v, a) for v, a in zip(direction, diagonal))
        for scale in (Fraction(-1, maximum), Fraction(-1, 2*maximum), 0, 1, 10**9):
            # Negative endpoint makes G singular, positive endpoint tests unlimited strength.
            g = [[d[i][j] + scale * direction[i]*direction[j] for j in range(n)] for i in range(n)]
            normalizer = norm(g)
            assert normalizer > 0
            for k in range(n+1):
                index = list(combinations(range(n), k))
                sector = []
                for u in index:
                    row = []
                    for v in index:
                        minor = determinant([[g[i][j] for j in v] for i in u])
                        base = prod(diagonal[i] for i in u) if u == v else 0
                        row.append(Fraction(base, norm(d)) / eps - minor / normalizer)
                    sector.append(row)
                for s in range(1, len(index)+1):
                    for subset in combinations(range(len(index)), s):
                        assert determinant([[sector[i][j] for j in subset] for i in subset]) >= 0
                        checked += 1
    return checked


def check_full_skew_degree():
    public, size = 6, 12
    checks = 0
    for seed in (1, 2):
        left = [((i*7+3) % 11)-5 for i in range(size)]
        right = [((i*i+seed*i) % 13)-6 for i in range(size)]
        def entry(i, j):
            baseline = (i+1)*(-1)**i if j == public+i else 0
            return baseline + left[i]*right[j] - right[i]*left[j]
        k = matrix(size, entry)
        @lru_cache(None)
        def coeff(mask):
            if not mask:
                return 1
            if mask.bit_count() % 2:
                return 0
            first = mask & -mask
            i = first.bit_length()-1
            others = mask ^ first
            value, sign = 0, 1
            while others:
                bit = others & -others
                value += sign * k[i][bit.bit_length()-1] * coeff(mask ^ first ^ bit)
                others ^= bit
                sign = -sign
            return value
        weights = [coeff(mask) for mask in range(1 << size)]
        walsh_in_place(weights, size)
        marginal = [0]*(1 << public)
        for idx, value in enumerate(weights):
            marginal[idx % (1 << public)] += value**2
        walsh_in_place(marginal, public)
        assert marginal[0] > 0
        for subset, moment in enumerate(marginal):
            if subset.bit_count() > 4 or subset.bit_count() % 2:
                assert moment == 0
                checks += 1
    return checks


if __name__ == "__main__":
    print("prefix-plus-test masses, signed atoms, crossing targets, padded row tests, native amplitudes, domination minors, full-update zero moments:",
          *check_masses(), check_crossings(), *check_padded(), check_rank_domination(), check_full_skew_degree())
