"""Verify finite calibration basins, controlled hitting voltages and the conditional restart coupling."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_cold_calibration_transient import ORIGIN, direct, explore, loss, moves
from two_positive_rounds_on_expander_copies import from_coordinates


def flag_alphabet():
    return [tuple(j << (2*i) for j in (1, 2, 3)) for i in range(7)] + [
        (1 << i,) for i in range(14, 42)
    ]


def components(states, columns):
    unused = set(states)
    groups = []
    while unused:
        seed = unused.pop()
        group, queue = {seed}, deque([seed])
        while queue:
            x = queue.popleft()
            for col in columns:
                y = x ^ col
                if y in unused:
                    unused.remove(y)
                    group.add(y)
                    queue.append(y)
        groups.append(group)
    return groups


def cell_topology():
    alphabet = flag_alphabet()
    units = {v for group in alphabet for v in group}
    pairs = {u ^ v for g, h in combinations(alphabet, 2) for u, v in product(g, h)}
    low = {0} | units | pairs
    assert (len(alphabet), len(units), len(pairs), len(low)) == (35, 49, 1155, 1205)
    columns = moves()
    predecessor, _ = explore(columns, 3, 0)
    assert len(predecessor) == 18251
    assert {x for x in predecessor if loss(x, 0) <= 2} == low
    for x in predecessor:
        assert direct(from_coordinates(x ^ ORIGIN), 0) == loss(x, 0)
    groups = components(low, columns)
    spectrum = Counter((min(loss(x, 0) for x in g), len(g)) for g in groups)
    large = {min(loss(x, 0) for x in g): g for g in groups if g & units}
    assert (len(groups), len(large[0]), len(large[1])) == (14, 376, 613)
    assert units <= large[0] | large[1]
    assert len(units & large[1]) == 37

    rng = Random(273133)
    max_length = steps = 0
    for defects in sorted(pairs):
        # Build a higher-loss original word carrying these two flags. XOR on
        # raw bits and an independent literal loss verify every translated path.
        background = 0
        for symbols in alphabet:
            if not any(defects & symbol for symbol in symbols):
                background ^= rng.choice((0, *symbols))
        assert loss(background ^ defects, 0) == loss(background, 0) + 2
        raw = bytearray(from_coordinates(background ^ defects ^ ORIGIN))
        initial = direct(raw, 0)
        x, length = defects, 0
        while x:
            i = predecessor[x]
            x ^= columns[i]
            raw[i] ^= 1
            assert direct(raw, 0) <= initial + 1
            length += 1
        assert raw == from_coordinates(background ^ ORIGIN)
        assert direct(raw, 0) == initial - 2
        steps += length
        max_length = max(max_length, length)
    return len(predecessor), dict(sorted(spectrum.items())), len(pairs), steps, max_length


def solve(matrix, rhs):
    a = [[F(v) for v in row] + [F(b)] for row, b in zip(matrix, rhs)]
    n = len(a)
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        divisor = a[j][j]
        a[j] = [v / divisor for v in a[j]]
        for i in range(n):
            if i != j:
                factor = a[i][j]
                a[i] = [y - factor*x for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


def policies(eta):
    levels = (0, 1, 1, 2, 2, 3, 3)
    edges = ((0, 1), (0, 3), (1, 3), (2, 4), (3, 5), (4, 5), (3, 6), (4, 6), (5, 6))
    n = len(levels)
    choices = []
    for i in range(n):
        neighbors = [j for j in range(n) if (min(i, j), max(i, j)) in edges]
        options = []
        for action in (0, 1):
            row = [F(0)]*n
            for j in neighbors:
                weight = 1 + ((2*i + j + action*(j%3+1)) % 4)
                row[j] = F(weight, 32) * eta**max(0, levels[j] - levels[i])
            row[i] = 1 - sum(row)
            options.append(row)
        choices.append(options)
    return levels, choices


def voltage_checks():
    counts, ratios = Counter(), []
    for eta in (F(1, 8), F(1, 128), F(1, 2048)):
        levels, choices = policies(eta)
        n, gamma = len(levels), 1 / (1 + eta)
        minima = [F(1)]*n
        all_values = []
        for actions in product((0, 1), repeat=n-1):
            kernel = [choices[i][a] for i, a in enumerate((0, *actions))]
            equations = [[F(i == j) - gamma*kernel[i][j] for j in range(1, n)] for i in range(1, n)]
            values = [F(1)] + solve(equations, [gamma*kernel[i][0] for i in range(1, n)])
            minima = list(map(min, minima, values))
            all_values.append(values)
            # The charge identity here uses nonreversible kernels and exact stationary masses.
            balance = [[kernel[j][i] - (i == j) for j in range(n)] for i in range(n-1)]
            pi = solve(balance + [[1]*n], [0]*(n-1) + [1])
            assert min(pi) > 0
            density = sorted(pi[i] / eta**levels[i] for i in range(n))
            assert all(b <= 4*a for a, b in zip(density, density[1:]))
            order = sorted(range(n), key=values.__getitem__)
            for m in range(1, n):
                inside, outside = order[:m], order[m:]
                flux = sum(pi[i]*kernel[i][j] for i in inside for j in outside)
                current = sum(pi[i]*eta*values[i] for i in inside)
                reverse = sum(pi[i]*kernel[i][j]*values[j] - pi[j]*kernel[j][i]*values[i]
                              for i in inside for j in outside)
                assert current == reverse >= flux*(values[order[m]] - values[order[m-1]])
                counts['ordered directed cuts'] += 1
            counts['stationary policies'] += 1
        assert minima in all_values
        for i in range(1, n):
            assert minima[i] == gamma * min(sum(p*v for p, v in zip(row, minima)) for row in choices[i])
            counts['adaptive Bellman equalities'] += 1
        ratios.append(float(min(minima)/eta))
    return dict(counts), ratios


def restart_controls():
    eta, p = F(1, 9), F(1, 7)
    host = [F(i, 17) for i in (9, 3, 4, 1)]
    unnorm = [v*eta**z.bit_count() for z, v in enumerate(host)]
    clean = [v/sum(unnorm) for v in unnorm]
    diagonal = list(map(min, host, clean))
    residual = 1 - sum(diagonal)
    joint = [[int(i == j)*diagonal[i] + (host[i]-diagonal[i])*(clean[j]-diagonal[j])/residual
              for j in range(4)] for i in range(4)]
    assert list(map(sum, joint)) == host and list(map(sum, zip(*joint))) == clean
    assert joint[0][0] == host[0]
    for g in product((0, 1), repeat=4):
        assert sum(p*joint[0][j]*g[j] for j in range(4)) <= p*sum(v*f for v, f in zip(clean, g))

    checks = 0
    for skeleton in product(range(3), repeat=5):
        paths = {(): F(1)}
        for i, address in enumerate(skeleton):
            new = {}
            for history, mass in paths.items():
                # On a clean block the true endpoint probability can depend on
                # the exterior record and on every previous successful restart.
                success = F(2 + (sum(history)+i+sum(skeleton)) % 5, 7)
                mark = success*(p/success) if address == 0 else F(0)
                new[history + (0,)] = mass*(1-mark)
                new[history + (1,)] = mass*mark
            paths = new
        assert sum(paths.values()) == 1 and paths[(0,)*5] == (1-p)**skeleton.count(0)
        for i, address in enumerate(skeleton):
            assert sum(v for h, v in paths.items() if h[i]) == p*(address == 0)
            checks += 1
    return 16, checks


if __name__ == '__main__':
    print('Repaired flag pairs, complete sublevels and literal path steps:', cell_topology(), flush=True)
    print('Directed voltage and optimal adaptive controls:', voltage_checks(), flush=True)
    print('Stationary couplings and conditioned restart frequencies:', restart_controls(), flush=True)
