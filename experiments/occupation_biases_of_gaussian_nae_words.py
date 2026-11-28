"""Exact occupation and conditional transport checks for fermionic Gaussian states."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import exp


def phase(value, power):
    a, b = value
    return ((a, b), (-b, a), (-a, -b), (b, -a))[power % 4]


def majorana(word, index):
    site, kind = divmod(index, 2)
    mask = 1 << site
    power = 2 * ((word & (mask - 1)).bit_count() % 2)
    if kind:
        power += 1 + 2 * bool(word & mask)
    return word ^ mask, power


def pair_action(word, i, j):
    y, first = majorana(word, j)
    z, second = majorana(y, i)
    return z, (first + second) % 4


def gaussian_state(n, gates):
    # (c + s gamma_i gamma_j) / sqrt(c²+s²) preserves quasifreeness.
    # Keep its common scalar out of the Gaussian-integer Fock amplitudes.
    state = [(0, 0)] * (1 << n)
    state[0] = (1, 0)
    weight = 1
    for i, j, c, s in gates:
        assert i != j
        result = [(c * a, c * b) for a, b in state]
        for x, amplitude in enumerate(state):
            y, power = pair_action(x, i, j)
            a, b = phase(amplitude, power)
            u, v = result[y]
            result[y] = u + s * a, v + s * b
        state = result
        weight *= c * c + s * s
    assert sum(a * a + b * b for a, b in state) == weight
    return state


def dense_gates(n):
    gates = []
    for layer in range(2):
        for i, j in combinations(range(n), 2):
            gates.append((2 * i + ((layer + j) % 2), 2 * j + ((i + layer) % 2),
                          1 + (i + j) % 3, 1 if (i + j + layer) % 2 else -2))
        gates.extend((2 * i, 2 * i + 1, 2, 1) for i in range(n))
    return gates


def occupations(state, order):
    weights = Counter()
    for x, (a, b) in enumerate(state):
        word = sum(((x >> site) & 1) << i for i, site in enumerate(order))
        weights[word] += a * a + b * b
    return {x: w for x, w in weights.items() if w}


def covariance_matrix(state, n):
    # Gamma_ij = <i gamma_i gamma_j> off diagonal, so Gamma_(2k,2k+1)=-<Z_k>.
    norm = sum(a * a + b * b for a, b in state)
    gamma = [[F(0) for _ in range(2 * n)] for _ in range(2 * n)]
    for i, j in combinations(range(2 * n), 2):
        real = imag = 0
        for x, amplitude in enumerate(state):
            y, power = pair_action(x, i, j)
            a, b = phase(amplitude, power + 1)
            u, v = state[y]
            real += u * a + v * b
            imag += u * b - v * a
        assert not imag
        gamma[i][j] = F(real, norm)
        gamma[j][i] = -gamma[i][j]
    return gamma


def check_pure_partner(state, n, order, prefix, length):
    # Keep the purification when there are unmeasured auxiliary modes. Project
    # the earlier occupations and compare both sides before normalizing them.
    fixed_mask = sum(1 << i for i in order[:length])
    fixed_value = sum((prefix >> j & 1) << i for j, i in enumerate(order[:length]))
    pinned = [value if x & fixed_mask == fixed_value else (0, 0) for x, value in enumerate(state)]
    norm = sum(u * u + v * v for u, v in pinned)
    site = order[length]
    a, b = 2 * site, 2 * site + 1
    row = [int(norm * entry) for entry in covariance_matrix(pinned, n)[a]]
    assert sum(value * value for value in row) == norm * norm
    assert abs(row[b]) < norm
    difference = [[0, 0] for _ in pinned]
    for x, amplitude in enumerate(pinned):
        if amplitude == (0, 0):
            continue
        if x >> site & 1:
            # Move (-i norm gamma_a - row[b] gamma_b) P1 to the left.
            terms = [(a, norm, 1), (b, row[b], 0)]
        else:
            terms = [(j, scale, 0) for j, scale in enumerate(row) if j != b and scale]
        for index, scale, extra_phase in terms:
            y, power = majorana(x, index)
            u, v = phase(amplitude, power + extra_phase)
            difference[y][0] += scale * u
            difference[y][1] += scale * v
    assert all(row_value == [0, 0] for row_value in difference)


def conditionals(weights, prefix, length):
    sides = [Counter(), Counter()]
    mask = (1 << length) - 1
    for x, count in weights.items():
        if x & mask == prefix:
            sides[(x >> length) & 1][x >> (length + 1)] += count
    return sides


def transport(left, right):
    # Integer max flow gives a coupling with marginals left/sum and right/sum.
    p, q = sum(left.values()), sum(right.values())
    source, sink = ('source',), ('sink',)
    capacity = {}

    def edge(u, v, cap):
        capacity.setdefault(u, {})[v] = cap
        capacity.setdefault(v, {})[u] = 0

    for x, count in left.items():
        edge(source, (0, x), q * count)
    for y, count in right.items():
        edge((1, y), sink, p * count)
    for x, y in product(left, right):
        if (x ^ y).bit_count() <= 1:
            edge((0, x), (1, y), p * q)
    sent = 0
    while sent < p * q:
        previous = {source: None}
        queue = deque([source])
        while queue and sink not in previous:
            u = queue.popleft()
            for v, cap in capacity[u].items():
                if cap and v not in previous:
                    previous[v] = u
                    queue.append(v)
        if sink not in previous:
            return False
        path = []
        v = sink
        while v != source:
            u = previous[v]
            path.append((u, v))
            v = u
        delta = min(capacity[u][v] for u, v in path)
        for u, v in path:
            capacity[u][v] -= delta
            capacity[v][u] += delta
        sent += delta
    flow = {(x, y): capacity[1, y].get((0, x), 0) for x, y in product(left, right)}
    assert all(sum(flow[x, y] for y in right) == q * left[x] for x in left)
    assert all(sum(flow[x, y] for x in left) == p * right[y] for y in right)
    assert all((x ^ y).bit_count() <= 1 for (x, y), w in flow.items() if w)
    return True


def hall_subsets(left, right):
    # An independent cut test on each small conditional support.
    keys = list(left)
    right_keys = list(right)
    indices = {y: i for i, y in enumerate(right_keys)}
    neigh = [sum(1 << indices[y] for y in right if (x ^ y).bit_count() <= 1) for x in keys]
    p, q = sum(left.values()), sum(right.values())
    seen_mass = {0: 0}
    left_mass = [0] * (1 << len(keys))
    neighborhoods = [0] * len(left_mass)
    for subset in range(1, len(left_mass)):
        low = subset & -subset
        j = low.bit_length() - 1
        prev = subset ^ low
        left_mass[subset] = left_mass[prev] + left[keys[j]]
        hood = neighborhoods[prev] | neigh[j]
        neighborhoods[subset] = hood
        if hood not in seen_mass:
            seen_mass[hood] = sum(right[y] for i, y in enumerate(right_keys) if hood >> i & 1)
        assert left_mass[subset] * q <= seen_mass[hood] * p
    return len(left_mass)


def check_state(state, n, order, clauses):
    k = len(order)
    weights = occupations(state, order)
    gamma = covariance_matrix(state, n)
    total = sum(weights.values())
    signs = {x: [1 - 2 * (x >> i & 1) for i in range(k)] for x in weights}
    bias = [F(sum(w * signs[x][i] for x, w in weights.items()), total) for i in range(k)]
    row_sum = [0] * k
    for i, physical in enumerate(order):
        assert bias[i] == -gamma[2 * physical][2 * physical + 1]
    for i, j in combinations(range(k), 2):
        measured = F(sum(w * signs[x][i] * signs[x][j] for x, w in weights.items()), total)
        cov = measured - bias[i] * bias[j]
        a, b = 2 * order[i], 2 * order[j]
        assert cov == gamma[a][b + 1] * gamma[a + 1][b] - gamma[a][b] * gamma[a + 1][b + 1]
        row_sum[i] += abs(cov)
        row_sum[j] += abs(cov)
    assert all(s <= 1 - b * b for s, b in zip(row_sum, bias))

    deg = Counter(i for clause, _ in clauses for i in clause)
    assert max(Counter(tuple(sorted(pair)) for clause, _ in clauses for pair in combinations(clause, 2)).values()) == 1
    loss = {x: sum(len({e * signs[x][i] for i, e in zip(clause, lit)}) == 1 for clause, lit in clauses)
            for x in weights}
    mean = F(sum(w * loss[x] for x, w in weights.items()), total)
    product_mean = sum((1 + sum(lit[i] * lit[j] * bias[clause[i]] * bias[clause[j]]
                                for i, j in combinations(range(3), 2))) / 4 for clause, lit in clauses)
    assert abs(mean - product_mean) <= (k - sum(b * b for b in bias)) / 8
    d = max(deg.values())
    cases = cuts = 0
    for length in range(k):
        for prefix in range(1 << length):
            left, right = conditionals(weights, prefix, length)
            if not (left and right):
                continue
            assert transport(left, right)
            check_pure_partner(state, n, order, prefix, length)
            if len(left) <= 10:
                cuts += hall_subsets(left, right)
            means = []
            for b, side in enumerate((left, right)):
                means.append(F(sum(w * loss[prefix | (b << length) | (y << (length + 1))]
                                   for y, w in side.items()), sum(side.values())))
            assert abs(means[0] - means[1]) <= 2 * d
            cases += 1
    for cutoff in set(loss.values()):
        if cutoff < mean:
            tail = F(sum(w for x, w in weights.items() if loss[x] <= cutoff), total)
            assert float(tail) <= exp(-float((mean - cutoff) ** 2) / (2 * k * d * d)) + 1e-14
    return cases, cuts


if __name__ == '__main__':
    bell = gaussian_state(2, [(0, 2, 1, 1)])
    assert occupations(bell, [0, 1]) == {0: 1, 3: 1}
    assert transport(*conditionals(occupations(bell, [0, 1]), 0, 0))
    assert transport(*conditionals(occupations(bell, [0]), 0, 0))
    # A parity-even classical mixture can violate the claim outside the Gaussian class.
    non_gaussian = {0: 1, 15: 1}
    assert not transport(*conditionals(non_gaussian, 0, 0))
    five = gaussian_state(5, dense_gates(5))
    six = gaussian_state(6, dense_gates(6))
    two = [((0, 1, 3), (-1, 1, -1)), ((2, 3, 4), (1, 1, -1))]
    one = [((0, 2, 3), (-1, 1, 1))]
    tests = [(five, 5, [0, 1, 2, 3, 4], two), (five, 5, [4, 2, 0, 1, 3], two),
             (six, 6, [0, 1, 2, 3], one), (six, 6, [4, 1, 0, 3, 2], two)]
    results = [check_state(*test) for test in tests]
    print(f'{sum(v[0] for v in results)} rational prefix couplings and Majorana partner identities, {sum(v[1] for v in results)} Hall cuts')
    print('pure and traced paired states, Wick covariances, NAE product means and one-sided tails passed')
    print('Bell occupation coupling passed; parity-even non-Gaussian mixture violates transport')
