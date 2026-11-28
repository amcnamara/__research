"""Finite quotient-Walsh, fidelity, and native three-phase filter controls."""

from fractions import Fraction
from itertools import combinations, product
from math import sqrt


def phase(value):
    return (-1) ** (value.bit_count() % 2)


def relative(word, row):
    u, v, w = (word >> i & 1 for i in row)
    return (u ^ v) | ((u ^ w) << 1)


def changes(row):
    a, b, c = (1 << i for i in row)
    return (0, a ^ b, a ^ c, b ^ c)


def syndrome_law(rows, masses=None):
    dist = {0: 1}
    for i, row in enumerate(rows):
        updated = {}
        for p, weight in dist.items():
            for q, delta in enumerate(changes(row)):
                target = p ^ delta
                local_weight = (9, 1, 1, 1)[q] if masses is None else masses[i][q]
                updated[target] = updated.get(target, 0) + local_weight * weight
        dist = updated
    assert sum(dist.values()) == 12 ** len(rows)
    return dist


def canonical_joins(rows):
    best = {0: (0, 0)}
    for i, row in enumerate(rows):
        updated = {}
        for p, (weight, word) in best.items():
            for q, delta in enumerate(changes(row)):
                candidate = (weight + bool(q), word | (q << (2*i)))
                key = p ^ delta
                if key not in updated or updated[key] > candidate:
                    updated[key] = candidate
        best = updated
    return {p: word for p, (_, word) in best.items()}


def fidelity(dist):
    return sum(sqrt(mass / sum(dist.values())) for mass in dist.values()) ** 2 / len(dist)


def all_amplitudes(rows):
    current = [(0, 1)]
    for row in rows:
        current = [(p ^ delta, a*(3 if q == 0 else -1))
                   for q, delta in enumerate(changes(row)) for p, a in current]
    return current


def born_probability(row_data, leaders, target):
    totals = {}
    for e, (p, a) in enumerate(row_data):
        residual = e ^ leaders[p]
        totals[residual] = totals.get(residual, 0) + phase(target & e) * a
    return Fraction(sum(x*x for x in totals.values()), len(leaders)*sum(a*a for _, a in row_data))


def encoded(word, rows):
    return sum(relative(word, row) << (2*i) for i, row in enumerate(rows))


def phase_spectrum(row, chosen):
    # Retain exactly the cut character perpendicular to the chosen edge.
    cut = next(relative(1 << v, row) for v in row if v not in chosen)
    i0 = next(q for q in (1, 2, 3) if q ^ cut in (1, 2, 3))
    equal_phases = {i0, i0 ^ cut}
    local = [0] + [1 if q in equal_phases else 1j for q in (1, 2, 3)]
    spectrum = [sum(phase(q & e)*local[q] for q in range(4)) for e in range(4)]
    weights = [int(round(z.real**2 + z.imag**2)) for z in spectrum]
    assert sum(weights) == 12
    for z in range(1, 4):
        assert sum(phase(z & e)*weights[e] for e in range(4)) == (8 if z == cut else 0)
    return spectrum


def phase_weights(row, chosen):
    return [int(round(abs(a)**2)) for a in phase_spectrum(row, chosen)]


def rank(words):
    basis = {}
    for value in words:
        while value:
            index = value.bit_length()-1
            if index not in basis:
                basis[index] = value
                break
            value ^= basis[index]
    return len(basis)


def sharp_rank_controls():
    for rows in [[(0, 1, 2)], [(0, 1, 2), (1, 2, 3)], [(0, 1, 2), (0, 2, 3), (1, 2, 3)]]:
        n = max(max(row) for row in rows)+1
        s = n-1  # All fixtures connected.
        best_rank = s
        nu = 0
        for edges in product(*(list(combinations(row, 2)) for row in rows)):
            nu = max(nu, rank(sum(1 << v for v in edge) for edge in edges))
            dist = syndrome_law(rows, [phase_weights(row, e) for row, e in zip(rows, edges)])
            support = [w for w in range(1 << s)
                       if sum(phase(w & p)*a for p, a in dist.items())]
            best_rank = min(best_rank, rank(support))
        assert best_rank == s-nu
        rel = [encoded(w, rows) for w in range(1 << s)]
        for offset in range(4 ** len(rows)):
            passed = sum(all((x ^ offset) >> (2*i) & 3 for i in range(len(rows))) for x in rel)
            assert passed == 0 or passed >= 2**(s-nu)


def rigid_control():
    rows = [r for r in combinations(range(5), 3) if r != (0, 1, 2)]
    physical = {encoded(word, rows) for word in range(32)}
    exact = [x for x in physical if all(x >> (2*i) & 3 for i in range(len(rows)))]
    assert len(physical) == 16 and len(exact) == 1
    dist = syndrome_law(rows)
    for v in range(5):
        degree = sum(v in row for row in rows)
        assert Fraction(sum(phase(p & (1 << v))*w for p, w in dist.items()), sum(dist.values())) == Fraction(2, 3)**degree
    lam = fidelity(dist)
    delta = Fraction(2, 3)**10 / 4
    assert lam < 1 - delta and 128*delta > Fraction(1, 4)
    actual = born_probability(all_amplitudes(rows), canonical_joins(rows), exact[0])
    assert 0 < actual < lam
    # Arbitrary real signs leave the magnitude of each nontrivial local bias at 2/3.
    for signs in product((-1, 1), repeat=3):
        spec = [sum(phase(e & q)*signs[q-1] for q in (1, 2, 3)) for e in range(4)]
        assert all(abs(sum(phase(e & u)*spec[e]**2 for e in range(4))) == 8 for u in (1, 2, 3))
    # Choose edges of a spanning tree from four distinct rows.
    tree = {(0, 1, 3): (0, 1), (0, 2, 3): (0, 2), (0, 1, 4): (0, 4),
            (1, 2, 3): (1, 3)}
    adjusted = syndrome_law(rows, [phase_weights(row, tree.get(row, row[:2])) for row in rows])
    assert len(set(adjusted.values())) == 1
    # Integer Gaussian amplitudes on each syndrome from the actual phase filter.
    sums = {0: 1}
    for row in rows:
        spectrum = phase_spectrum(row, tree.get(row, row[:2]))
        updated = {}
        for p, amplitude in sums.items():
            for change, local_amplitude in zip(changes(row), spectrum):
                key = p ^ change
                updated[key] = updated.get(key, 0) + amplitude*local_amplitude
        sums = updated
    count = (4 ** len(rows)) // len(dist)
    for p, value in sums.items():
        norm = int(round(value.real**2 + value.imag**2))
        assert Fraction(norm, count * adjusted[p]) == Fraction(1, 3 ** len(rows))
    return lam, actual


def coupled_control():
    # Independent quotient factors, sharing their first raw site.
    base = [(0, 1, 2)]*3
    rows = base + [(0, 3, 4)]*3
    dist = syndrome_law(rows)
    local = syndrome_law(base)
    assert sorted(dist.values()) == sorted(a*b for a in local.values() for b in local.values())
    lam = fidelity(local)
    leaders = canonical_joins(rows)
    amplitudes = all_amplitudes(rows)
    # Nonzero cycle in block two, added to the leader using block one's syndrome.
    # The choice of section now couples the two pieces even though noise factors.
    coupled = {p: v ^ (((1 << 6) | (1 << 8)) if p & 2 else 0) for p, v in leaders.items()}
    assert any(coupled[p] != v for p, v in leaders.items())
    offsets = sum(a << (2*i) for i, a in enumerate((0, 1, 2)*2))
    targets = {encoded(word, rows) ^ offsets for word in range(32)}
    for decoder in (leaders, coupled):
        probs = {x: born_probability(amplitudes, decoder, x) for x in targets}
        assert sum(probs.values()) == 1
        for subset in ((0,), (1,), (0, 1)):
            groups = {}
            for x, mass in probs.items():
                label = tuple(x >> (6*i) & 63 for i in subset)
                groups[label] = groups.get(label, 0) + mass
            assert max(groups.values()) <= lam ** len(subset) + 1e-12
        # All 16 targets lie in the same affine bank; exactly one is perfect.
        assert sum(all(x >> (2*i) & 3 for i in range(6)) for x in targets) == 1
    return lam


if __name__ == '__main__':
    sharp_rank_controls()\n    cap, exact = rigid_control()
    print(f'nine distinct native tests: exact-word probability {exact}, fidelity bound {cap:.9f}')
    print('optimal phase rank checked on three scopes; 16 equal masses, flat overlap squared 3^-9')
    print(f'coupled two-piece test: individual gadget cap {coupled_control():.9f}, joint cap its square')
