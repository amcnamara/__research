"""Exact controls for signed full-cut laws of the averaged SAT metric."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod

import averaged_guard_metrics as metric


def atoms_and_edges(edges, charges):
    scopes = [[j for j, edge in enumerate(edges) if v in edge]
              for v in range(len(charges))]
    atoms = [[a for a in product(range(2), repeat=3) if sum(a) % 2 == q]
             for q in charges]
    ports = [(u, scopes[u].index(e), v, scopes[v].index(e))
             for e, (u, v) in enumerate(edges)]
    return atoms, ports


def syndrome(stars, ports):
    return sum((stars[u][a] ^ stars[v][b]) << i
               for i, (u, a, v, b) in enumerate(ports))


def coefficients(nodes):
    return [prod(Fraction(y, y-x) for y in nodes if y != x) for x in nodes]


@cache
def read_vector(vec):
    if vec in (metric.ZERO, metric.ONE):
        return -1, int(vec == metric.ONE)
    return next((v, mask) for v in range(4) for mask in range(16)
                if metric.frame(v, mask) == vec)


def read(vec, word):
    v, mask = read_vector(vec)
    return mask if v < 0 else (mask >> word[v]) & 1


def compiled_gates(exclusions):
    gates = []
    single = [tuple(metric.ONE if row == i else metric.ZERO for row in range(8))
              for i in range(8)]

    def total(parts):
        v = parts[0]
        for other in parts[1:]:
            out = metric.add_labels(v, other)
            gates.append((v, other, out))
            v = out
        return v

    for excluded in exclusions:
        total(single)
        for j in range(3):
            total([v for i, v in enumerate(single) if i >> j & 1])
        for v in range(4):
            flags = [tuple(metric.frame(v, 1 << a) if row == excluded else metric.ZERO
                           for row in range(8)) for a in range(4)]
            total(flags)
            for j in range(3):
                total([flags[a] for a, atom in enumerate(metric.ATOMS[v]) if atom[j]])
    return gates


def k4_metric_check():
    atoms, ports = atoms_and_edges(metric.EDGES, metric.CHARGE)
    assert atoms == metric.ATOMS
    by_size = defaultdict(list)
    by_mask = Counter()
    for word in product(range(4), repeat=4):
        stars = [atoms[v][a] for v, a in enumerate(word)]
        mask = syndrome(stars, ports)
        by_mask[mask] += 1
        by_size[mask.bit_count()].append((word, mask))
    assert len(by_mask) == 32 and set(by_mask.values()) == {8}
    pairs, loss_cases, max_error = 0, 0, Fraction()
    for excluded in (range(1, 8), range(8)):
        pts, _ = metric.compiled_group(excluded)
        lookup = {pt: i for i, pt in enumerate(pts)}
        layers, weights = {}, {}
        for j in (1, 5):
            outcomes = [(word, x) for word, _ in by_size[j] for x in range(8)]
            layers[j] = [sum(read(pt[x], word) << i for i, (word, x) in enumerate(outcomes))
                         for pt in pts]
            weights[j] = len(outcomes)
        for i, k in combinations(range(len(pts)), 2):
            observed = {j: Fraction((bits[i] ^ bits[k]).bit_count(), weights[j])
                        for j, bits in layers.items()}
            target = Fraction(metric.distance((0, pts[i]), (0, pts[k])), 2048)
            assert (5*observed[1] - observed[5])/4 == target
            error = abs(observed[1] - target)
            assert error <= Fraction(1, 96)
            max_error = max(max_error, error)
            pairs += 1
        gates = [tuple(lookup[v] for v in gate) for gate in compiled_gates(excluded)]
        for word, mask in by_size[1]:
            if mask != 1 << 5:  # K4's last edge avoids both first partial sums.
                continue
            for x in range(8):
                bits = [read(pt[x], word) for pt in pts]
                failed = 0
                for i, j, k in gates:
                    a, b, c = bits[i], bits[j], bits[k]
                    failed += sum(mid not in (left, right)
                                  for mid, left, right in ((a,0,c),(b,0,c),(0,a,b),(c,a,b)))
                assert failed == int(x in excluded)
                loss_cases += 1
    return pairs, loss_cases, max_error


def cube_local_check():
    edges = [(v, v ^ (1 << j)) for v in range(8) for j in range(3)
             if v < v ^ (1 << j)]
    atoms, ports = atoms_and_edges(edges, [1] + [0]*7)
    scopes = [tuple(face) for face in combinations(range(8), 2)]
    scopes += [tuple(v for v in range(8) if (v >> j) & 1 == a)
               for j in range(3) for a in (0, 1)]
    internal = [sum(1 << i for i, (v, w) in enumerate(edges) if v in scope and w in scope)
                for scope in scopes]
    nodes = (1, 3, 5, 7, 9)
    wts = coefficients(nodes)
    totals = Counter()
    target = [Counter() for _ in scopes]
    layers = [defaultdict(Counter) for _ in scopes]
    for word in product(range(4), repeat=8):
        mask = syndrome([atoms[v][a] for v, a in enumerate(word)], ports)
        j = mask.bit_count()
        totals[j] += 1
        for sz, scope in enumerate(scopes):
            atom = tuple(word[v] for v in scope)
            if not mask & internal[sz]:
                target[sz][atom] += 1
            if j in nodes:
                layers[sz][j][atom] += 1
    events = 0
    for sz, scope in enumerate(scopes):
        total = sum(target[sz].values())
        for atom in product(range(4), repeat=len(scope)):
            recovered = sum(w * Fraction(layers[sz][j][atom], totals[j])
                            for w, j in zip(wts, nodes))
            assert recovered == Fraction(target[sz][atom], total)
            events += 1
    return len(scopes), events


def interpolation_check():
    tests = 0
    for M in (97, 1024, 8191):
        for k in range(1, 18):
            h = (M-1) // (2*k*k)
            if h == 0:
                continue
            nodes = [1 + 2*h*i*i for i in range(k+1)]
            wts = coefficients(nodes)
            assert all(sum(w * x**degree for w, x in zip(wts, nodes)) == int(degree == 0)
                       for degree in range(k+1))
            negative = -sum(w for w in wts if w < 0)
            assert negative <= Fraction(4, h)
            t0, t1 = Fraction(1), Fraction(M+1, M-1)
            for _ in range(1, k):
                t0, t1 = t1, 2*Fraction(M+1, M-1)*t1-t0
            assert negative >= (t1-1)/2 >= Fraction(k*k, M-1)
            tests += 1
    return tests


if __name__ == '__main__':
    print('K4 signed quotient pairs, optimal raw fillings, maximum pair error:', k4_metric_check())
    print('Cube context scopes and joint atoms:', cube_local_check())
    print('Exact signed extrapolations and Chebyshev lower bounds:', interpolation_check())
