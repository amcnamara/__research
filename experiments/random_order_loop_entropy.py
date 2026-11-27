"""Controls for random-order entropy and sharing the auxiliary magic-square qubit."""
from fractions import Fraction
from itertools import permutations, product
from math import log2

from masked_torus_holonomies import Torus, charges, fold, install, multiply


def entropy(counts):
    total = sum(counts)
    return sum(n / total * log2(total / n) for n in counts if n)


def entropy_checks(masks):
    # Four joint eigenvectors. V_i exchanges the two two-dimensional sign spaces
    # by rotations with entries of magnitude 3/5 and 4/5 in each off-diagonal block.
    words = [sum(((x & mask).bit_count() % 2) << i
                 for i, mask in enumerate(masks)) for x in range(4)]
    transitions = []
    for i in range(len(masks)):
        classes = [[x for x in range(4) if (words[x] >> i) & 1 == bit]
                   for bit in (0, 1)]
        changes = []
        for bit, block in enumerate(classes):
            for row, x in enumerate(block):
                for col, y in enumerate(classes[1 - bit]):
                    diff = words[x] ^ words[y]
                    assert diff & (1 << i)
                    weight = 9 if row == col else 16  # in units of 1/100
                    changes.append((diff, weight))
        assert sum(w for _, w in changes) == 100
        transitions.append(changes)

    n = len(masks)
    expected_survival = sum(Fraction(w, 100 * diff.bit_count())
                            for changes in transitions for diff, w in changes)
    survival_total = 0
    orders = list(permutations(range(n)))
    for order in orders:
        prefix = 0
        previous_entropy = 0
        for i in order:
            survival = sum(w for diff, w in transitions[i] if not diff & prefix)
            survival_total += survival
            prefix |= 1 << i
            counts = [sum((word & prefix) == y for word in words) for y in range(1 << n)]
            next_entropy = entropy(counts)
            assert next_entropy - previous_entropy + 1e-12 >= survival / 100
            previous_entropy = next_entropy
    assert expected_survival == Fraction(survival_total, 100 * len(orders))
    expected_other_flips = sum(Fraction(w * (diff.bit_count() - 1), 100)
                               for changes in transitions for diff, w in changes)
    assert 2 >= expected_survival >= n * n / (n + expected_other_flips)


def symplectic(p, q):
    x, z = p
    a, b = q
    return ((x & b).bit_count() + (z & a).bit_count()) % 2


def route_shared_pairs(r):
    torus = Torus(4)
    edges, indices = install(torus)
    horizontal = [indices[frozenset(((t, 0), (t, 1)))] for t in range(4)]
    vertical = [indices[frozenset(((0, t), (1, t)))] for t in range(4)]

    def loops(operators):
        return tuple(fold(operators[j] for j in path) for path in (horizontal, vertical))

    h, v = [p[:2] for p in loops(edges)]
    assert symplectic(h, v)
    complement = [p for p in product(range(4), repeat=2)
                  if not symplectic(p, h) and not symplectic(p, v)]
    h2, v2 = next((a, b) for a, b in permutations(complement, 2) if symplectic(a, b))
    output = []
    for j in range(r):
        # A map of Hermitian Pauli generators that preserves all pair commutations
        # extends multiplicatively, preserving every local product including phases.
        a, b = 1 << j, 1 << ((j + 1) % r)
        generators = []
        for p in ((1, 0), (2, 0), (0, 1), (0, 2)):
            x = a * symplectic(p, h) + b * symplectic(p, h2)
            z = a * symplectic(p, v) + b * symplectic(p, v2)
            generators.append((x, z, (x & z).bit_count() % 4))
        transformed = []
        for x, z, phase in edges:
            word = x | (z << 2)
            op = fold(g for i, g in enumerate(generators) if word & (1 << i))
            transformed.append(multiply((0, 0, phase), op))
        assert charges(torus, transformed) == charges(torus, edges)
        new_h, new_v = loops(transformed)
        assert new_h[:2] == (0, a) and new_v[:2] == (a, 0)
        output.append((new_h[:2], new_v[:2]))
    return output


if __name__ == '__main__':
    configurations = list(product((1, 2, 3), repeat=4))
    for masks in configurations:
        entropy_checks(masks)
    allocations = 0
    for r in range(2, 9):
        pairs = route_shared_pairs(r)
        for load in range(1, 13):
            boxes = pairs * load
            e = sum(symplectic(v, h) for i, (_, v) in enumerate(boxes)
                    for j, (h, _) in enumerate(boxes) if i != j)
            assert r * (len(boxes) + e) == len(boxes) ** 2
            allocations += 1
    print(f'{len(configurations)} rotation ensembles, '
          f'{24 * len(configurations)} entropy orders, '
          f'{allocations} sharp torus allocations')
