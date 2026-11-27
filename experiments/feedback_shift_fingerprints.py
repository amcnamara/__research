"""Exact controls for the cyclic fingerprint transfer, with no quantum simulator."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb, log2
from random import Random


def trace_product(matrices):
    """Sparse exact multiplication. Keys are directed state pairs."""
    current = matrices[0]
    for matrix in matrices[1:]:
        by_source = defaultdict(list)
        for (u, v), weight in matrix.items():
            by_source[u].append((v, weight))
        result = defaultdict(int)
        for (start, u), weight in current.items():
            for end, following in by_source[u]:
                result[start, end] += weight * following
        current = result
    return sum(weight for (start, end), weight in current.items() if start == end)


def mass(machine):
    matrices = []
    for site in machine:
        matrix = defaultdict(int)
        for bit in range(2):
            for u, v, _, weight in site[bit]:
                matrix[u, v] += weight
        matrices.append(matrix)
    return Fraction(trace_product(matrices), 1 << len(machine))


def pair_transfer(machine, other, prefix, length, offset, equal=True):
    """Includes the uniform data input and the Fourier prefix shifts."""
    assert len(machine) == len(other) and 0 <= length <= len(machine)
    matrices = []
    for i, (left, right) in enumerate(zip(machine, other)):
        matrix = defaultdict(int)
        for bit in range(2):
            for h in range(2 if i < length else 1):
                sign = -1 if ((prefix >> i) & h) else 1
                other_bit = bit ^ ((offset >> i) & 1) ^ h
                for u, v, label, weight in left[bit]:
                    for uu, vv, other_label, other_weight in right[other_bit]:
                        if not equal or label == other_label:
                            matrix[(u, uu), (v, vv)] += sign * weight * other_weight
        matrices.append(matrix)
    return Fraction(trace_product(matrices), 1 << (len(machine) + length))


def normalization(machine):
    mean = mass(machine)
    total = pair_transfer(machine, machine, 0, 0, 0, equal=False)
    agreement = pair_transfer(machine, machine, 0, 0, 0)
    return mean if mean > 0 and total == mean * mean and agreement == total else None


def tagged_moments(machines):
    constants = [normalization(machine) for machine in machines]
    assert all(constants)

    @lru_cache(None)
    def moment(prefix, length, offset):
        value = 0
        for tag in range(2):
            for h in range(2 if length else 1):
                other = tag ^ (offset & 1) ^ h
                transfer = pair_transfer(
                    machines[tag], machines[other], prefix >> 1,
                    max(0, length - 1), offset >> 1
                )
                sign = -1 if prefix & h else 1
                value += sign * transfer / (constants[tag] * constants[other])
        return value / (4 if length else 2)

    return moment


def parity(x):
    return x.bit_count() % 2


def recover_periods(dimension, moment):
    basis = [1 << i for i in range(dimension)]
    separating = []
    while True:
        failed = next((s for s in basis if moment(0, 0, s) != 1), None)
        if failed is None:
            return basis, separating
        prefix = 0
        for j in range(1, dimension + 1):
            if moment(prefix, j, 0) == moment(prefix, j, failed):
                prefix |= 1 << (j - 1)
            assert moment(prefix, j, 0) > moment(prefix, j, failed)
        pivot = next(s for s in basis if parity(prefix & s))
        basis = [s ^ (pivot if parity(prefix & s) else 0) for s in basis if s != pivot]
        separating.append(prefix)


def mod_three_machine(n, shift, seed, multiplier):
    """Conjugate the state at every boundary by a different arbitrary permutation."""
    rng = Random(seed)
    gauges = []
    for _ in range(n):
        states = list(range(3))
        rng.shuffle(states)
        gauges.append(states)
    sites = []
    for i in range(n):
        site = [[], []]
        for bit in range(2):
            value = bit ^ ((shift >> i) & 1)
            for state in range(3):
                following = (state + value) % 3
                if i == n - 1:
                    following = -following % 3
                label = int(i == 0 and state == 0)
                weight = multiplier if i == 0 else 1
                site[bit].append((gauges[i][state], gauges[(i + 1) % n][following], label, weight))
        sites.append(site)
    return sites


def affine_seven_machine(n, seed):
    """Noncommuting input-dependent affine permutations and a cyclic twist."""
    rng = Random(seed)
    tables = []
    description = []
    for i in range(n):
        site = [[], []]
        parameters = []
        for bit in range(2):
            a = rng.choice((1, 2, 4))
            b = rng.randrange(7)
            parameters.append((a, b))
            for state in range(7):
                following = (a * state + b) % 7
                if i == n - 1:
                    following = 3 * following % 7
                # Only a binary quotient at two boundaries is visible.
                label = int(i in {0, n // 2} and state in {0, 1, 3})
                site[bit].append((state, following, label, 1))
        tables.append(site)
        description.append(parameters)
    return tables, description


def run_seven(parameters, word):
    labels = []
    for initial in range(7):
        state = initial
        bits = []
        for i, site in enumerate(parameters):
            bits.append(int(i in {0, len(parameters) // 2} and state in {0, 1, 3}))
            a, b = site[(word >> i) & 1]
            state = (a * state + b) % 7
        if (3 * state) % 7 == initial:
            labels.append(tuple(bits))
    assert len(labels) == 1
    return labels[0]


def direct_rows(outputs):
    fibers = defaultdict(list)
    for x, label in enumerate(outputs):
        fibers[label].append(x)
    size = len(outputs)
    return [
        Fraction(sum(sum((-1) ** parity(z & x) for x in fiber) ** 2 for fiber in fibers.values()), size * size)
        for z in range(size)
    ]


def span(basis):
    points = {0}
    for v in basis:
        points |= {x ^ v for x in points}
    return points


def all_subspaces(n):
    result = {frozenset({0})}
    for subspace in range(1, 1 << n):
        additions = {
            flat | frozenset(x ^ subspace for x in flat) for flat in result if subspace not in flat
        }
        result.update(additions)
    return result


def check_prefixes(n, sigma):
    a = mod_three_machine(n, 0, 218, Fraction(2, 3))
    b = mod_three_machine(n, sigma, 184, Fraction(5, 7))
    moment = tagged_moments((a, b))
    outputs = [int(((x >> 1) ^ (sigma if x & 1 else 0)).bit_count() % 3 == 0) for x in range(1 << (n + 1))]
    rows = direct_rows(outputs)
    checks = 0
    for j in range(n + 2):
        for v in range(1 << j):
            for offset in range(len(outputs)):
                direct = sum(rows[z] * (-1) ** parity(z & offset) for z in range(v, len(outputs), 1 << j))
                assert moment(v, j, offset) == direct
                checks += 1
    basis, separators = recover_periods(n + 1, moment)
    assert span(basis) == {0, (sigma << 1) | 1}
    assert all(rows[row] > 0 for row in separators)
    assert max(moment(0, 0, s) for s in range(len(outputs)) if s not in span(basis)) <= Fraction(3, 4)
    return checks


def check_affine_impurity(n):
    checks = 0
    fiber = {x for x in range(1 << n) if x.bit_count() % 3 == 0}
    for flat in all_subspaces(n):
        representatives = set(range(1 << n))
        while representatives:
            shift = min(representatives)
            coset = {x ^ shift for x in flat}
            representatives -= coset
            outside = len(coset - fiber)
            if outside:
                assert outside * (n + 1) >= len(coset)
            else:
                assert len(coset) ** 2 <= 1 << n
            checks += 1
    return checks


def check_large_example(n, sigma):
    machines = [mod_three_machine(n, switch, seed, 1) for switch, seed in ((0, 17), (sigma, 31))]
    moments = tagged_moments(machines)
    basis, separators = recover_periods(n + 1, moments)
    assert basis == [2 * sigma + 1]
    word = basis[0] >> 1
    # Bounded-occurrence native source: cyclic triples with all distinguished
    # literals chosen positive at sigma, followed by clauses with only one true.
    clauses = []
    for i in range(n):
        variables = (i, (i + 1) % n, (i + 2) % n)
        for flip in ((0, 0, 0), (0, 1, 1)):
            clauses.append(tuple((v, ((sigma >> v) & 1) ^ f) for v, f in zip(variables, flip)))
    assert all(any(((word >> v) & 1) == wanted for v, wanted in clause) for clause in clauses)
    return len(separators), len(clauses)



def check_address_obstruction():
    n, m, addresses = 4, 5, 8
    clauses = [((0, 1, 2), 0), ((1, 2, 3), 2), ((0, 2, 3), 5), ((0, 1, 3), 7), ((0, 1, 2), 4)]
    outputs = []
    for t in range(2 * addresses * (1 << n)):
        c, i, x = t & 1, (t >> 1) % addresses, t // (2 * addresses)
        bit = 0
        if i < m:
            positions, forbidden = clauses[i]
            local = sum(((x >> pos) & 1) << j for j, pos in enumerate(positions))
            bit = int(local == 0) if c == 0 else int(local != forbidden)
        outputs.append(bit)
    rows = direct_rows(outputs)
    q = sum(rows[z] for z in range(1, 2 * addresses, 2))
    active = sum(rows[2 * addresses:])
    assert q == Fraction(9 * m, 32 * addresses)
    assert active == Fraction(7 * m, 32 * addresses)
    size = len(outputs)
    good = {s for s in range(1 << n) if sum(
        sum(((s >> pos) & 1) << j for j, pos in enumerate(positions)) == forbidden
        for positions, forbidden in clauses
    ) == 0}
    shift_count = 1 << n
    full = (1 << shift_count) - 1
    row_equations = defaultdict(Fraction)
    for z, prob in enumerate(rows):
        keep = sum(1 << s for s in range(shift_count) if not parity(z & (1 + 2 * addresses * s)))
        row_equations[keep] += prob
    for s in range(shift_count):
        failures = sum(
            sum(((s >> pos) & 1) << j for j, pos in enumerate(positions)) == forbidden
            for positions, forbidden in clauses
        )
        direct = Fraction(sum(outputs[x] == outputs[x ^ (1 + 2 * addresses * s)] for x in range(size)), size)
        assert direct == 1 - Fraction(3 * m + failures, 4 * addresses)
    states = {full: Fraction(1)}
    wanted = sum(1 << s for s in good)
    for trials in range(5):
        prob = sum(pr * Fraction((survive & wanted).bit_count(), survive.bit_count())
                   for survive, pr in states.items() if survive)
        assert prob <= Fraction(len(good), shift_count) * (1 - q + active) ** trials
        following = defaultdict(Fraction)
        for survive, pr in states.items():
            for keep, chance in row_equations.items():
                following[survive & keep] += pr * chance
        states = following


def check_collision_approximation():
    # A finite uncancelled 2-state product with zeros and competing directions.
    rng = Random(3603)
    n, width = 6, 2
    factors = [
        [[[rng.randrange(4) for _ in range(width)] for _ in range(width)] for _ in range(2)]
        for _ in range(n)
    ]
    identity = tuple(int(i == j) for i in range(width) for j in range(width))

    def extend(row, matrix):
        return tuple(sum(row[i * width + k] * matrix[k][j] for k in range(width))
                     for i in range(width) for j in range(width))

    def evaluate(s):
        row = identity
        for i, site in enumerate(factors):
            row = extend(row, site[(s >> i) & 1])
        return sum(row[i * width + i] for i in range(width))

    # Bins with base 9/8 provide exact per-step entrywise control. Zero is separate.
    powers = [Fraction(1)]
    while powers[-1] <= (3 * width) ** n:
        powers.append(powers[-1] * Fraction(9, 8))

    def bins(row):
        from bisect import bisect_right
        return tuple(-1 if x == 0 else bisect_right(powers, x) - 1 for x in row)

    # Regular shift language requires even total parity.
    sketches = {(0, bins(identity)): (identity, 0)}
    for i, site in enumerate(factors):
        following = {}
        for (p, _), (row, mask) in sketches.items():
            for bit in range(2):
                updated = extend(row, site[bit])
                following.setdefault((p ^ bit, bins(updated)), (updated, mask | (bit << i)))
        sketches = following
    witness = max((word for (p, _), (_, word) in sketches.items() if p == 0), key=evaluate)
    best = max(evaluate(s) for s in range(1 << n) if parity(s) == 0)
    assert evaluate(witness) * Fraction(9, 8) ** n >= best
    return best, evaluate(witness)


def main():
    bad_weights = [[[(0, 0, 0, 1), (1, 1, 0, 1)], [(0, 0, 0, 1)]]]
    bad_labels = [[[(0, 0, 0, 1), (1, 1, 1, 1)], [(0, 0, 0, 1), (1, 1, 1, 1)]]]
    duplicate = [[[(0, 0, 0, 1), (1, 1, 0, 1)], [(0, 0, 1, 1), (1, 1, 1, 1)]]]
    assert [normalization(machine) for machine in (bad_weights, bad_labels, duplicate)] == [None, None, 2]
    check_address_obstruction()
    best, approximate = check_collision_approximation()
    prefix_checks = check_prefixes(4, 0b1011)
    machines, parameters = zip(*(affine_seven_machine(4, seed) for seed in (21, 3)))
    assert all(normalization(machine) == 1 for machine in machines)
    moment = tagged_moments(machines)
    labels = [run_seven(parameters[x & 1], x >> 1) for x in range(32)]
    rows = direct_rows(labels)
    assert rows == [moment(z, 5, 0) for z in range(32)]
    basis, _ = recover_periods(5, moment)
    assert span(basis) == {s for s in range(32) if all(labels[x] == labels[x ^ s] for x in range(32))}
    flat_checks = sum(check_affine_impurity(n) for n in (3, 4, 5))
    for n in (2, 4, 8, 16, 32, 64):
        assert sum(comb(n, k) for k in range(0, n + 1, 3)) % 2 == 1
    p = Fraction(sum(comb(32, k) for k in range(0, 33, 3)), 1 << 32)
    entropy_floor = float(2 * p * (1 - p)) * (32 * log2(4 / 3) + log2(9 / 8))
    separators, clauses = check_large_example(16, 0xD3A1)
    print(f"{prefix_checks} exact signed prefix/offset comparisons; 32 quotient-circuit Fourier rows")
    print(f"{flat_checks} affine impurity/size checks; degree controls up to 64; H(Z_32) >= {entropy_floor:.3f} bits")
    print(f"16-bit hidden source word from {separators} separators, {clauses} original clauses pass")
    print(f"16 exact SAT-offset collisions and 5 survival budgets; fixed-width approximation {approximate}/{best}")
    print("Constant weighted multiplicity, functionality, and noncommuting mod-7 cyclic controls passed.")


if __name__ == "__main__":
    main()
