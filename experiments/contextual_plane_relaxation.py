"""Integer Gram and classical-loss checks for a Mermin–Peres guarded clause."""

from collections import Counter
from itertools import combinations, product


BITS3 = tuple(product((0, 1), repeat=3))
I2 = (1, 0, 0, 1)
X = (0, 1, 1, 0)
Z = (1, 0, 0, -1)
XZ = (0, -1, 1, 0)


def kron(a, b):
    return tuple(a[2*(r//2) + c//2] * b[2*(r % 2) + c % 2]
                 for r in range(4) for c in range(4))


I4 = kron(I2, I2)
ZERO = (0,)*16


def scale(k, matrix):
    return tuple(k*v for v in matrix)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def mul(a, b):
    return tuple(sum(a[4*r+k]*b[4*k+c] for k in range(4))
                 for r in range(4) for c in range(4))


def trace(a):
    return sum(a[5*i] for i in range(4))


def observable(projectors, values):
    """Return eight times the sign observable for a Boolean function of one context."""
    return tuple(sum((1-2*b)*p[j] for p, b in zip(projectors, values)) for j in range(16))


def square_contexts():
    # Y = i XZ; the tensor YY is the real symmetric matrix −XZ tensor XZ.
    square = (kron(X, I2), kron(I2, X), kron(X, X),
              kron(I2, Z), kron(Z, I2), kron(Z, Z),
              kron(X, Z), kron(Z, X), scale(-1, kron(XZ, XZ)))
    for a in square:
        assert all(a[4*r+c] == a[4*c+r] for r in range(4) for c in range(4))
        assert mul(a, a) == I4
    scopes = [(3*i, 3*i+1, 3*i+2) for i in range(3)]
    scopes.extend((i, i+3, i+6) for i in range(3))
    contexts = []
    for number, indices in enumerate(scopes):
        matrices = tuple(square[i] for i in indices)
        parity = int(number == 5)
        for a, b in combinations(matrices, 2):
            assert mul(a, b) == mul(b, a)
        assert mul(mul(*matrices[:2]), matrices[2]) == scale(1-2*parity, I4)
        projectors = []
        for word in BITS3:
            # J is 8P where P is the product of the three spectral projectors.
            j = I4
            for a, b in zip(matrices, word):
                j = mul(j, add(I4, scale(1-2*b, a)))
            assert trace(j) == (8 if sum(word) % 2 == parity else 0)
            assert mul(j, j) == scale(8, j)
            projectors.append(j)
        assert tuple(map(sum, zip(*projectors))) == scale(8, I4)
        assert all(mul(a, b) == ZERO for a, b in combinations(projectors, 2))
        for i in range(3):
            assert observable(projectors, [w[i] for w in BITS3]) == scale(8, matrices[i])
        contexts.append((indices, parity, matrices, projectors))
    return contexts


def split_clauses(six, helpers):
    a, b, c, d, e, f = six
    u, v, w = helpers
    return ((a, b, u), (1-u, c, v), (1-v, d, w), (1-w, e, f))


def nae_failure(row):
    return int(row[0] == row[1] == row[2])


def nae_pair(row, s):
    a, b, c = row
    return ((a, b, s), (1-s, c, 0))


def compiled_rows(six):
    # The old clause occupies the first three literal ports, the guard the final three.
    helpers = tuple(int(not any(six[:stop])) for stop in (2, 3, 4))
    rows = []
    for row in split_clauses(six, helpers):
        rows.extend(nae_pair(row, int(not any(row[:2]))))
    return rows


def local_minima():
    ternary_min = {row: min(sum(map(nae_failure, nae_pair(row, s))) for s in (0, 1))
                   for row in BITS3}
    costs = {}
    for six in product((0, 1), repeat=6):
        costs[six] = min(sum(ternary_min[t] for t in split_clauses(six, helpers))
                         for helpers in BITS3)
        assert costs[six] == int(not any(six)) == sum(map(nae_failure, compiled_rows(six)))
    return costs


def check_contextual_block(contexts):
    guard_count = gram_entries = 0
    for old in BITS3:
        for _, parity, matrices, projectors in contexts:
            for forbidden in BITS3:
                if sum(forbidden) % 2 == parity:
                    continue
                trials = [compiled_rows((*old, *(x ^ y for x, y in zip(w, forbidden))))
                          for w in BITS3]
                signed = []
                for row_index in range(8):
                    rows = [trial[row_index] for trial in trials]
                    vectors = [scale(8, I4)]  # The anchor also checks all first moments.
                    vectors.extend(observable(projectors, [t[i] for t in rows]) for i in range(3))
                    weights = Counter()
                    for p, t in zip(projectors, rows):
                        if trace(p):
                            assert not nae_failure(t)
                            weights[(1, *(1-2*b for b in t))] += trace(p)
                    assert sum(weights.values()) == 32
                    for i, j in product(range(4), repeat=2):
                        # Vectors are scaled by 8; the inner product is trace(A^T B)/4.
                        lhs = sum(a*b for a, b in zip(vectors[i], vectors[j]))
                        rhs = sum(mass * signs[i] * signs[j] for signs, mass in weights.items())
                        assert lhs == 8*rhs
                        gram_entries += 1
                    signed.append(vectors[1:])
                # The two signs of every NAE helper, every chain link and all three
                # square variables match across each occurrence of its vector.
                for i in range(4):
                    assert signed[2*i][2] == scale(-1, signed[2*i+1][0])
                    assert signed[2*i+1][2] == scale(8, I4)
                for i in range(3):
                    assert signed[2*i+1][1] == scale(-1, signed[2*i+2][0])
                guard_vectors = (signed[4][1], signed[6][1], signed[7][1])
                assert guard_vectors == tuple(scale(8*(1-2*s), a)
                                              for a, s in zip(matrices, forbidden))
                old_vectors = (signed[0][0], signed[0][1], signed[2][1])
                assert old_vectors == tuple(scale(8*(1-2*s), I4) for s in old)
                guard_count += 1
    return guard_count, gram_entries


def check_classical_block(contexts, costs):
    histogram = Counter()
    scores = {}
    for square_word in product((0, 1), repeat=9):
        guard_rows = []
        failed_contexts = 0
        for indices, parity, _, _ in contexts:
            actual = tuple(square_word[i] for i in indices)
            failed_contexts += sum(actual) % 2 != parity
            for forbidden in BITS3:
                if sum(forbidden) % 2 != parity:
                    guard_rows.append(tuple(a ^ b for a, b in zip(actual, forbidden)))
        assert len(guard_rows) == 24 and failed_contexts % 2 == 1
        histogram[failed_contexts] += 1
        for old in BITS3:
            minimized = sum(costs[(*old, *row)] for row in guard_rows)
            assert minimized == (int(not any(old))*failed_contexts)
            scores[old] = min(minimized, scores.get(old, minimized))
    assert min(histogram) == 1 and sum(histogram.values()) == 512
    assert scores == {row: int(not any(row)) for row in BITS3}
    return histogram


if __name__ == "__main__":
    contexts = square_contexts()
    costs = local_minima()
    print("Six-bit guard minima:", len(costs))
    print("Guarded clauses and NAE Gram entries:", *check_contextual_block(contexts))
    print("Classical failed-context counts:", dict(sorted(check_classical_block(contexts, costs).items())))
