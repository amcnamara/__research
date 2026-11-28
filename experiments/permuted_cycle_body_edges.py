"""Check the averaged 341/342 transfer against scalar activities on a single ring."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb

from interior_selector_marginal import A, W, bridge, mul, private, trace_chain


def even_block(matrix):
    return ((matrix[0][0], matrix[0][1] + matrix[0][2]),
            (matrix[1][0], matrix[1][1] + matrix[1][2]))


def symmetrizer(letters):
    equations = []
    for (a, b), (c, d) in letters:
        equations.append((b, d - a, -c))
    (a, b, c), (d, e, f) = equations
    h, i, j = b * f - c * e, c * d - a * f, a * e - b * d
    if h < 0:
        h, i, j = -h, -i, -j
    assert h > 0 and h * j > i * i
    for truth, ((a, b), (c, d)) in enumerate(letters):
        first, off, last = h * a + i * c, h * b + i * d, i * b + j * d
        assert off == i * a + j * c and first > 0
        determinant = first * last - off ** 2
        assert determinant > 0 if truth else determinant == 0
    return ((h, i), (i, j))


def form(matrix, left, right):
    return sum(left[i] * matrix[i][j] * right[j] for i, j in product(range(2), repeat=2))


def scalar_activities(letters, fraction):
    """Find a Perron tilt with the indicated false-letter frequency."""
    def activities(blend):
        values = [[(1 - blend) * letters[1][i][j] + blend * letters[0][i][j]
                   for j in range(2)] for i in range(2)]
        (a, b), (c, d) = values
        root = (a + d + ((a - d) ** 2 + 4 * b * c).sqrt()) / 2
        left, right = (c, root - a), (b, root - a)
        norm = sum(l * r for l, r in zip(left, right))
        false, true = [form(m, left, right) / norm for m in letters]
        return false, true, blend * false / root

    low, high = Decimal(0), Decimal(1)
    if fraction == low or fraction == high:
        return activities(fraction)[:2]
    for _ in range(120):
        middle = (low + high) / 2
        false, true, freq = activities(middle)
        if freq < fraction:
            low = middle
        else:
            high = middle
    assert abs(freq - fraction) < Decimal("1e-33")
    return false, true


def check(k, maximum):
    full = [mul(private(c), bridge(k)) for c in (0, 1)]
    probe = [mul(private(c, probe=True), bridge(k, demand=1)) for c in (0, 1)]
    low = min(x for m in probe for row in m for x in row)
    high = max(x for m in probe for row in m for x in row)
    rho = Fraction(W ** k + 2, W ** k - 1)
    letters = list(map(even_block, full))
    metric = symmetrizer(letters)
    # The coefficient of z^j counts words with j false letters without averaging.
    traces = [[]]
    symmetric = [[1]]
    permutation_factor = Fraction(1)
    pencil = [[tuple(map(Decimal, row)) for row in m] for m in letters]
    probes = rational = tilts = 0
    for m in range(1, maximum + 1):
        tr = [0] * (m + 1)
        for word in product(range(2), repeat=m):
            matrices = [full[c] for c in word]
            ctl = trace_chain(matrices)
            tr[word.count(0)] += ctl
            for pr in probe:
                actual = trace_chain(matrices + [pr])
                assert low * ctl <= actual <= 3 * rho * high * ctl
                probes += 1
        traces.append(tr)
        # Cycle-index recurrence for the trace on the symmetric tensor space.
        coeffs = [0] * (m + 1)
        for size in range(1, m + 1):
            for a, x in enumerate(traces[size]):
                for b, y in enumerate(symmetric[m - size]):
                    coeffs[a + b] += x * y
        assert all(c % m == 0 for c in coeffs)
        symmetric.append([c // m for c in coeffs])
        if m > 1:
            permutation_factor *= 1 + (rho ** 2 - 1) / m
        for j in range(m + 1):
            av = Fraction(tr[j], comb(m, j))
            sym = Fraction(symmetric[m][j], comb(m, j))
            assert sym <= permutation_factor * av
            for vec in ((1, 0), (0, 1), (1, 1), (2, -1), (1, 3)):
                dual = tuple(sum(metric[i][a] * vec[a] for a in range(2)) for i in range(2))
                norm = sum(a * b for a, b in zip(dual, vec))
                false, true = [Fraction(form(mat, dual, vec), norm) for mat in letters]
                assert false ** j * true ** (m - j) <= sym
                rational += 1
            with localcontext() as ctx:
                ctx.prec = 80
                false, true = scalar_activities(pencil, Decimal(j) / m)
                raw = Decimal(av.numerator) / av.denominator
                model = false ** j * true ** (m - j)
                assert raw <= 3 * (m + 1) * model
                iso = Decimal(15 * A + 3) / (15 * A + 5)
                spread = (Decimal(rho.numerator) / rho.denominator) ** 2
                assert iso / spread <= false / true <= iso * spread
                tilts += 1
    return probes, rational, tilts


if __name__ == "__main__":
    counts = [check(k, 7) for k in (1, 2, 4)]
    probes, rational, tilts = map(sum, zip(*counts))
    print(f"Checked {probes:,} twisted-probe traces and {rational} rational symmetric-tensor bounds.")
    print(f"Verified both activity controls at {tilts} interpolating trace coefficients over three spacers.")
