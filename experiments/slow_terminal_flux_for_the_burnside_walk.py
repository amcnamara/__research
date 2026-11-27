"""Exact finite controls for the named-pair Burnside walk and its composition."""

from fractions import Fraction as F
from itertools import combinations, product


def different(word, u, v):
    return ((word >> u) ^ (word >> v)) & 1


def observable(word, u, v):
    return 1 - 2 * different(word, u, v)


def weighted_kernel(n, bundles, named):
    """Compress parallel physical edges into the event at least one opens."""
    words = range(1 << n)
    kernel = [[F(0) for _ in words] for _ in words]
    weights = []
    disconnected = []
    for x in words:
        eligible = [(u, v, k) for u, v, k in bundles if different(x, u, v)]
        weights.append(1 << sum(k for u, v, k in eligible))
        disconnection = F(0)
        for opened in product((False, True), repeat=len(eligible)):
            bonds = []
            mass = F(1)
            for (u, v, k), active in zip(eligible, opened):
                if active:
                    bonds.append((u, v))
                mass *= F((1 << k) - 1 if active else 1, 1 << k)
            fibre = [y for y in words if all(different(y, u, v) for u, v in bonds)]
            assert x in fibre
            signs = {observable(y, *named) for y in fibre}
            if len(signs) == 2:
                disconnection += mass
            for y in fibre:
                kernel[x][y] += mass / len(fibre)
        disconnected.append(disconnection)
        assert sum(kernel[x]) == 1
        assert sum(p * observable(y, *named) for y, p in enumerate(kernel[x])) == (
            observable(x, *named) * (1 - disconnection))
    law = [F(w, sum(weights)) for w in weights]
    for x, y in combinations(words, 2):
        assert law[x] * kernel[x][y] == law[y] * kernel[y][x]
    return kernel, law, disconnected


def check_slow_observable():
    # Short, strong edge bundles give an exhaustible multigraph control.
    # Each layer has one edge. The extra leaf 4 observes site 0 with noise,
    # making both signs possible even inside a fixed bulk-orientation sector.
    bundles = [(0, 1, 80), (2, 3, 80), (0, 2, 10), (1, 3, 10),
               (0, 3, 13), (1, 2, 13), (0, 4, 10)]
    kernel, law, disconnection = weighted_kernel(5, bundles, (4, 3))
    words = range(len(law))
    macro = [observable(x, 0, 2) for x in words]
    signs = [observable(x, 4, 3) for x in words]
    mean = sum(p * s for p, s in zip(law, signs))
    sign_error = sum(law[x] for x in words if macro[x] != signs[x])
    one_step_flip = sum(law[x] * kernel[x][y] for x in words for y in words
                        if macro[x] != macro[y])
    long_lag = 100_000
    covariance_bound = 1 - 4 * sign_error - 2 * long_lag * one_step_flip - mean ** 2
    assert mean > F(94, 100) and covariance_bound > F(1, 50)
    # Direct exact conditional means on the bond disconnection observable.
    for phase in (None, -1, 1):
        chosen = [x for x in words if phase is None or macro[x] == phase]
        mass = sum(law[x] for x in chosen)
        conditional_mean = sum(law[x] * signs[x] for x in chosen) / mass
        flow = sum(law[x] * kernel[x][y] for x in chosen for y in words if y not in chosen)
        rates = {}
        for sign in (-1, 1):
            selected = [x for x in chosen if signs[x] == sign]
            rates[sign] = sum(law[x] * disconnection[x] for x in selected) / sum(law[x] for x in selected)
        flux_ratio = (rates[-1] - rates[1]) / sum(rates.values())
        bound = 4 * flow / (mass * sum(rates.values()))
        assert abs(flux_ratio - conditional_mean) <= bound
        if phase is None:
            assert flux_ratio == mean
        else:
            assert phase * flux_ratio > F(9, 10)
    return float(mean), long_lag, float(covariance_bound)


def check_sheets():
    # The bipartite double cover of the triangle has six sites.
    n = 6
    base_edges = [(2 * a + b, 2 * c + (1 - b)) for a, c in combinations(range(3), 2) for b in (0, 1)]
    edges = base_edges + [(i + n, j + n) for i, j in base_edges]
    edges += [(i, n + j) for i in range(n) for j in (i, i ^ 1)]
    gauge_pattern = sum(1 << i for i in range(n) if i % 2)
    mask = (1 << n) - 1
    partition = {s: F(0) for s in (-1, 1)}
    inner_words = 0
    for word in range(1 << (2 * n)):
        x, y = word & mask, word >> n
        swapped = sum(((y >> (i ^ 1)) & 1) << i for i in range(n))
        other = x | (swapped << n)
        energy = sum(not different(word, i, j) for i, j in edges)
        assert energy == sum(not different(other, i, j) for i, j in edges)
        sx, sy = (x ^ gauge_pattern).bit_count(), (y ^ gauge_pattern).bit_count()
        minority = min(sx, n - sx) + min(sy, n - sy)
        if minority < 2:
            relative = 1 if (2 * sx < n) == (2 * sy < n) else -1
            failures = sum(observable(word, i, i + n) != relative for i in range(n))
            assert failures <= minority
            if minority == 0:
                assert energy == n
            partition[relative] += F(1, 1 << energy)
            inner_words += 1
    assert partition[-1] == partition[1]
    return 1 << (2 * n), inner_words


def check_paths():
    unequal, equal = F(0), F(1)
    for length in range(1, 17):
        equal, unequal = equal / 2 + unequal, equal + unequal / 2
        correlation = (equal - unequal) / (equal + unequal)
        assert correlation == F(-1, 3) ** length
    for n in [1, 5, 85, 1290, 65538, 10 ** 12 + 9]:
        denom = 1
        while denom < 10 * n:
            denom *= 9
        count = (2 * denom + n - 1) // n
        z = F(1, denom)
        assert count <= 180 and n * count * z >= 2
        assert n * count * z / (1 - z ** 2) < F(22, 10)
    ell, rho, degree = F(1, 2048), F(1, 96), 65538
    assert degree * ell / 3 > 2 and degree * (19 * rho / 80 - ell) > 1
    assert (2 + 2 * F(22, 10)) * ell < F(1, 250)
    assert 1 - 4 * ell - F(985, 1000) ** 2 > F(1, 50)


def check_articulation():
    left = [(0, 1, 1), (0, 2, 2), (1, 2, 1)]
    right = [(0, 1, 2), (0, 2, 1), (1, 2, 3)]
    to_right = {0: 0, 1: 3, 2: 4}
    joined = left + [(to_right[i], to_right[j], k) for i, j, k in right]

    def relative_kernel(n, bundles):
        kernel, law, _ = weighted_kernel(n, bundles, (1, 2))
        masks = range(1 << (n - 1))
        full = (1 << n) - 1
        transition = [[kernel[x << 1][y << 1] + kernel[x << 1][(y << 1) ^ full]
                       for y in masks] for x in masks]
        quotient = [law[x << 1] + law[(x << 1) ^ full] for x in masks]
        return transition, quotient

    p, lp = relative_kernel(3, left)
    q, lq = relative_kernel(3, right)
    both, lb = relative_kernel(5, joined)
    for x in range(16):
        assert lb[x] == lp[x & 3] * lq[x >> 2]
        for y in range(16):
            assert both[x][y] == p[x & 3][y & 3] * q[x >> 2][y >> 2]
    return 16 ** 2


if __name__ == '__main__':
    check_paths()
    words, interiors = check_sheets()
    mean, lag, covariance = check_slow_observable()
    print(f'{words} double-cover energies, {interiors} inner words, exact sheet symmetry and path tilts')
    print(f'multigraph control mean {mean:.6f}, covariance at lag {lag} at least {covariance:.6f}')
    print(f'correct equilibrium and opposite restricted flux, {check_articulation()} relative-kernel products')
