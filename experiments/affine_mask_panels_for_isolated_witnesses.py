"""Exact small affine-panel Fourier recovery and statistical-query controls."""

from fractions import Fraction
from itertools import product
from random import Random


def dot(a, b):
    return (a & b).bit_count() & 1


def xor_subset(vectors, mask):
    value = 0
    for i, vector in enumerate(vectors):
        if (mask >> i) & 1:
            value ^= vector
    return value


def frequency(columns, witness):
    return sum(dot(c, witness) << i for i, c in enumerate(columns))


def combined(panel, u):
    offsets, columns = zip(*panel)
    return xor_subset(offsets, u), tuple(xor_subset(row, u) for row in zip(*columns))


def basis(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            j = vector.bit_length() - 1
            if j not in pivots:
                pivots[j] = vector
                break
            vector ^= pivots[j]
    return tuple(pivots.values())


def subspace(origin, directions):
    return [origin ^ xor_subset(directions, mask) for mask in range(1 << len(directions))]


def label(panel, t, w):
    return sum(dot(w, a ^ xor_subset(cols, t)) << i for i, (a, cols) in enumerate(panel))


def cascade():
    n, t_dim = 6, 6
    full = tuple(1 << i for i in range(n))
    panels = [((0, full), (1, full))]
    for j in range(n-1):
        cols = (1 << j, 1 << (j+1)) + (0,)*(t_dim-2)
        panels.append(((1 << j, cols),))

    t_points = range(1 << t_dim)
    counts = rounds = 0
    for w in range(1 << n):
        feasible = list(range(1 << n))
        observations = [[label(panel, t, w) for t in t_points] for panel in panels]
        dimensions = []
        while len(feasible) > 1:
            w0 = feasible[0]
            directions = basis(w1 ^ w0 for w1 in feasible[1:])
            dimensions.append(len(directions))
            new_equations = []
            for panel, observations_on_panel in zip(panels, observations):
                for u in range(1, 1 << len(panel)):
                    a, columns = combined(panel, u)
                    freq_directions = basis(frequency(columns, b) for b in directions)
                    if len(freq_directions) > 1:
                        continue
                    active = []
                    for f in subspace(frequency(columns, w0), freq_directions):
                        total = sum((-1)**(dot(f, t) ^ dot(u, b))
                                    for t, b in enumerate(observations_on_panel))
                        counts += 1
                        if total:
                            assert abs(total) == len(t_points)
                            active.append((f, int(total < 0)))
                    assert active == [(frequency(columns, w), dot(a, w))]
                    f, intercept = active[0]
                    new_equations.append((a, intercept))
                    new_equations.extend((c, (f >> i) & 1) for i, c in enumerate(columns))
            feasible = [x for x in feasible if all(dot(c, x) == b for c, b in new_equations)]
            assert w in feasible and len(feasible) < 1 << len(directions)
            rounds += 1
        assert feasible == [w]
        assert dimensions == [6, 5, 4, 3, 2, 1]
    return counts, rounds


def sq_test():
    # A parity of two labels is entirely determined by the known component of
    # the witness, and changes with t. The third label has rank zero but its
    # intercept depends on the unknown witness, so it stays outside K0.
    origin = 8
    directions = (1, 2, 4)
    panel = ((1, (1, 2)), (9, (9, 2)), (4, (0, 0)))
    k, nt = len(panel), 4
    known = []
    bound = 0
    for u in range(1, 1 << k):
        a, columns = combined(panel, u)
        r = len(basis(frequency(columns, b) for b in directions))
        if r == 0 and not any(dot(b, a) for b in directions):
            known.append(u)
        else:
            bound += Fraction(1, 1 << r)
    assert known == [3]
    labels0 = [label(panel, t, origin) for t in range(nt)]
    null_rows = [[b for b in range(1 << k) if all(dot(u, b ^ labels0[t]) == 0 for u in known)]
                 for t in range(nt)]
    assert dot(3, labels0[0]) != dot(3, labels0[1])
    assert all(len(row) == 4 for row in null_rows)
    witnesses = subspace(origin, directions)
    rng = Random(3701)
    count = 0

    def check(phi):
        null = sum(Fraction(sum(phi[t][j] for j in row), len(row))
                   for t, row in enumerate(null_rows)) / nt
        true = [Fraction(sum(phi[t][label(panel, t, w)] for t in range(nt)), nt)
                for w in witnesses]
        assert sum((v-null)**2 for v in true) <= bound*len(witnesses)
        # Compare exact conditional Fourier expansion to the direct truth table.
        for t, row in enumerate(null_rows):
            fourier_total = sum(sum(phi[t][j] * (-1)**dot(u, j) for j in range(1 << k))
                                * (-1)**dot(u, labels0[t]) for u in [0]+known)
            assert Fraction(fourier_total, 1 << k) == Fraction(sum(phi[t][j] for j in row), len(row))

    for h, u in product(range(nt), range(1 << k)):
        check([[(-1)**(dot(h, t) ^ dot(u, b)) for b in range(1 << k)] for t in range(nt)])
        count += 1
    for _ in range(64):
        check([[rng.choice((-1, 0, 1)) for _ in range(1 << k)] for _ in range(nt)])
        count += 1
    return count


def informative_multilabel_queries():
    # Every informative row-combination has full residual rank four.
    origin = 16
    first = (1, 2, 4, 8)
    second = (2, 3, 8, 12)
    third = tuple(a ^ b ^ (origin if i == 0 else 0) for i, (a, b) in enumerate(zip(first, second)))
    panel = ((0, first), (0, second), (origin, third))
    residual_ranks = []
    for u in range(1, 8):
        _, columns = combined(panel, u)
        residual_ranks.append(len(basis(frequency(columns, w) for w in first)))
    assert residual_ranks == [4]*6+[0]
    lookup = [[label(panel, t, origin ^ w) for t in range(16)] for w in range(16)]
    allowed = [[y for y in range(8) if dot(7, y) == dot(7, lookup[0][t])] for t in range(16)]
    assert all(len(row) == 4 for row in allowed)
    tests = 0
    rng = Random(199)
    queries = [[[(-1)**(dot(f, t) ^ dot(u, b)) for b in range(8)] for t in range(16)]
               for f, u in product(range(16), range(8))]
    queries += [[[rng.choice((-1, 1)) for _ in range(8)] for _ in range(16)] for _ in range(32)]
    for phi in queries:
        null = Fraction(sum(sum(phi[t][j] for j in row) for t, row in enumerate(allowed)), 64)
        values = [Fraction(sum(phi[t][b] for t, b in enumerate(row)), 16) for row in lookup]
        assert sum((v-null)**2 for v in values) / 16 <= Fraction(6, 16)
        tests += 1
    return tests



def orthogonal_queries():
    tests = 0
    for d in range(1, 6):
        # The public affine offset has a known nonzero coordinate. Each
        # sinusoidal query picks exactly one of the 2^d conditional targets.
        origin = 1 << d
        panel = ((origin, tuple(1 << i for i in range(d))),)
        for f in range(1 << d):
            correlations = []
            for x in range(1 << d):
                total = sum((-1)**(dot(f, t) ^ label(panel, t, origin ^ x)) for t in range(1 << d))
                correlations.append(Fraction(total, 1 << d))
            assert sum(v*v for v in correlations) == 1
            assert sum(v != 0 for v in correlations) == 1
            assert correlations[f] == -1
            tests += 1
    return tests


if __name__ == "__main__":
    print("Cascade characters and strict rank rounds on all 64 witnesses:", *cascade())
    print("Residual null/Fourier comparisons and tight independent-mask queries:",
          sq_test() + informative_multilabel_queries(), orthogonal_queries())
