"""Compare Pauli transcript scores to direct projective measurements on two qubits."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random


def symplectic(left, right):
    _, x, z = left
    _, u, v = right
    return ((x & v).bit_count() + (z & u).bit_count()) % 2


def multiply(left, right):
    s, x, z = left
    t, u, v = right
    return s * t * (-1) ** ((z & u).bit_count() % 2), x ^ u, z ^ v


def correlation(schedule, selected):
    op = (1, 0, 0)
    for t in reversed(range(len(schedule))):
        if symplectic(schedule[t], op):
            return 0
        if t in selected:
            op = multiply(schedule[t], op)
    return op[0] * (op[1:] == (0, 0))


def transcript(schedule, outcome):
    size = 4
    norm = 0
    for basis in range(size):
        vec = [int(j == basis) for j in range(size)]
        for (sign, x, z), bit in zip(schedule, outcome):
            new = vec.copy()
            for j in range(size):
                new[j ^ x] += sign * (-1) ** ((bit + (z & j).bit_count()) % 2) * vec[j]
            vec = new
        norm += sum(v * v for v in vec)
    return F(norm, size * 4**len(schedule))


def joint(schedule, evidence):
    pairs = list(evidence.items())
    total = 0
    for subset in range(1 << len(pairs)):
        selected = {t: b for j, (t, b) in enumerate(pairs) if subset >> j & 1}
        total += (-1) ** (sum(selected.values()) % 2) * correlation(schedule, selected)
    return F(total, 1 << len(pairs))


def graph_control(n, edges):
    model = []
    for i in range(n):
        a = (1, 1 << i, sum(1 << j for j in range(i) if (j, i) in edges))
        b = (1, 0, 1 << (n + i))
        c = multiply(a, b)
        assert multiply(multiply(a, b), c) == (1, 0, 0)
        model.extend((a, b, c))
    for i, j in combinations(range(len(model)), 2):
        expected = i % 3 != 1 and j % 3 != 1 and (i // 3, j // 3) in edges
        assert symplectic(model[i], model[j]) == expected
    largest = max(mask.bit_count() for mask in range(1 << n)
                  if all(not (mask >> i & mask >> j & 1) for i, j in edges))
    # Place all weighted choices in the commuting tail, or test all schedules for two vertices.
    if n == 2:
        def kept(order):
            return sum(not any(symplectic(model[x], model[y]) for y in order[i + 1:])
                       for i, x in enumerate(order))
        assert max(map(kept, permutations(range(6)))) == n + 2 * largest


def main():
    random = Random(1783)
    paulis = [(s, x, z) for s in (-1, 1) for x in range(4) for z in range(4)
              if (x or z) and (x & z).bit_count() % 2 == 0]
    evidence_checks = readback_checks = 0
    for _ in range(24):
        model = random.sample(paulis, 3)
        sites = [0, 1, 2, 0, 1]
        random.shuffle(sites)
        schedule = [model[i] for i in sites]
        dist = {b: transcript(schedule, b) for b in product(range(2), repeat=len(sites))}
        assert sum(dist.values()) == 1
        for pattern in product((-1, 0, 1), repeat=len(sites)):
            evidence = {i: b for i, b in enumerate(pattern) if b >= 0}
            assert joint(schedule, evidence) == sum(p for b, p in dist.items()
                                                    if all(b[i] == v for i, v in evidence.items()))
            evidence_checks += 1
        options = [[j for j, x in enumerate(sites) if x == i] for i in range(3)]
        corner = tuple(random.choices((0, 1), k=3))
        positions = list(product(*options))
        exact_score = sum(joint(schedule, dict(zip(choice, corner))) for choice in positions) / len(positions)
        by_history = sum(p * F(sum(tuple(bits[j] for j in choice) == corner for choice in positions),
                               len(positions)) for bits, p in dist.items())
        assert exact_score == by_history
        for j in range(len(sites)):
            extended = schedule + [schedule[j]]
            match_minus_mismatch = sum((-1) ** (bits[j] ^ bits[-1]) * transcript(extended, bits)
                                       for bits in product(range(2), repeat=len(extended)))
            assert match_minus_mismatch == int(all(not symplectic(schedule[j], op) for op in schedule[j + 1:]))
            readback_checks += 1
    count_graphs = 0
    for n in (2, 3, 4, 5):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            graph_control(n, {edge for j, edge in enumerate(possible) if (mask >> j) & 1})
            count_graphs += 1
    print(f"{evidence_checks} exact evidence probabilities, 24 histogram scores, "
          f"{readback_checks} projective readbacks and {count_graphs} graph encodings")


if __name__ == "__main__":
    main()
