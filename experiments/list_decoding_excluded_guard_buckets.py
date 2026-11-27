"""Fixed GF(8) guard-bucket tables and soft Reed--Solomon list recovery."""

from fractions import Fraction
from itertools import combinations, product

from coded_tangent_readout import FIELD_SIZE, INVERSE, MUL, interpolate, prefix_roots


q = FIELD_SIZE


def fibres(Q):
    return [[sum(1 << u for u in range(q) if MUL[a][u] & (Q-1) == b)
             for b in range(Q)] for a in range(1, q)]


def field_values(word):
    """Use direct powers, independently of the interpolator's prefix recursion."""
    values = []
    for z in range(q):
        value, power = 0, 1
        for c in word:
            value ^= MUL[c][power]
            power = MUL[z][power]
        values.append(value)
    return values


def hits(table, Q):
    return [sum((MUL[a][u] & (Q-1)) == b for a, b in enumerate(table, 1) if b is not None)
            for u in range(q)]


def scores(table, Q):
    reports = sum(b is not None for b in table)
    return [Fraction(reports - Q*h, Q*(q-1)) for h in hits(table, Q)]


def inner_controls(Q, report_limit):
    cells = fibres(Q)
    # On symbol coordinates the column Gram of the incidence matrix is
    # (q - q/Q) I + (q/Q - 1) J, including for the full-width case.
    for u, v in product(range(q), repeat=2):
        common = sum(bool(s >> u & 1 and s >> v & 1) for row in cells for s in row)
        assert common == (q-1 if u == v else q//Q-1)

    tables = tight = 0
    for t in range(report_limit + 1):
        for chosen in combinations(range(q-1), t):
            for labels in product(range(Q), repeat=t):
                exclusions = [cells[j][b] for j, b in zip(chosen, labels)]
                counts = [sum(mask >> u & 1 for mask in exclusions) for u in range(q)]
                energy = sum((t-Q*h)**2 for h in counts)
                # Clear the denominator [Q(q-1)]^2 in the stated energy bound.
                assert sum(t-Q*h for h in counts) == 0
                assert energy <= q*(Q-1)**2*t
                tight += t > 0 and energy == q*(Q-1)**2*t
                uncovered = counts.count(0)
                assert uncovered*(t+(Q-1)**2) <= q*(Q-1)**2
                tables += 1

    extremal = 0
    for U in range(1, 1 << q):
        # At each multiplier, report if and only if any bucket misses U.
        # This attains the maximum sound reporting rate for this exact U.
        table = [next((b for b, mask in enumerate(row) if not (mask & U)), None) for row in cells]
        t = sum(b is not None for b in table)
        assert all(h == 0 for u, h in enumerate(hits(table, Q)) if U >> u & 1)
        delta = Fraction(t, q-1)
        rhs = Fraction(1, q) + Fraction(q-1, q*(Q-1)**2)*delta
        assert Fraction(1, U.bit_count()) >= rhs
        extremal += 1
    return tables, tight, extremal


def single_symbol(t):
    # For Q=4 a projection fibre consists of two points separated by 4/a.
    # The excluded pairs, translated by t, are edges y--2y on nonzero GF(8).
    table = []
    for a in range(1, q):
        difference = MUL[4][INVERSE[a]]
        y = MUL[difference][INVERSE[1 ^ 2]]
        first, second = MUL[a][t ^ y] & 3, MUL[a][t ^ MUL[2][y]] & 3
        assert first == second
        table.append(first)
    assert hits(table, 4) == [0 if u == t else 2 for u in range(q)]
    return table


def two_symbols(offset):
    # Table relative to the pair 0,1. Choose an exclusion covering each
    # other symbol at least twice, so clipping selects precisely those two.
    options = [sorted(set(range(4)) - {0, MUL[a][1] & 3}) for a in range(1, q)]
    base = next(t for t in product(*options) if min(hits(t, 4)[2:]) >= 2)
    return [b ^ (MUL[a][offset] & 3) for a, b in enumerate(base, 1)]


def identically_zero(poly, word):
    # Compose as a formal polynomial in X using Horner in Y. Point evaluations
    # over eight field elements would be insufficient at the degrees used here.
    result = []
    for j in reversed(range(max(j for _, j in poly) + 1)):
        acc = [0] * (len(result) + len(word))
        for i, a in enumerate(result):
            for k, b in enumerate(word):
                acc[i+k] ^= MUL[a][b]
        for (i, a), c in poly.items():
            if a == j:
                if i >= len(acc):
                    acc.extend([0] * (1+i-len(acc)))
                acc[i] ^= c
        while acc and not acc[-1]:
            acc.pop()
        result = acc
    return not result


def decode_control(tables, Q, k, scale, expected):
    positive = [[max(Fraction(), g) for g in scores(row, Q)] for row in tables]
    points = {(z, u): int(scale*a) for z, col in enumerate(positive)
              for u, a in enumerate(col) if int(scale*a)}
    p, degree, cost, _ = interpolate(points, k)
    roots, _ = prefix_roots(p, k)
    integral_roots = set()
    above = set()
    energy = sum(x*x for row in positive for x in row)
    for coeff in product(range(q), repeat=k):
        values = field_values(coeff)
        weight = sum(points.get((z, u), 0) for z, u in enumerate(values))
        if weight > degree:
            above.add(coeff)
            score = sum(positive[z][u] for z, u in enumerate(values))
            if coeff in expected:
                assert score**2 > (k-1)*energy
        if identically_zero(p, coeff):
            integral_roots.add(coeff)
    assert above == expected and above <= roots == integral_roots
    recovered = {coeff for coeff in roots
                 if sum(points.get((z, u), 0) for z, u in enumerate(field_values(coeff))) > degree}
    assert recovered == expected
    return degree, cost, len(roots), len(above)


def main():
    local = [inner_controls(Q, limit) for Q, limit in [(2, 7), (4, 7), (8, 2)]]
    # A full set of co-targeted hits saturates the energy inequality at every
    # width. At full width it also attains the avoidance bound on q-1 symbols.
    for Q in (2, 4, 8):
        for t in range(q):
            table = [MUL[a][t] & (Q-1) for a in range(1, q)]
            assert sum(g*g for g in scores(table, Q)) == Fraction(q*(Q-1)**2, (q-1)*Q**2)
            if Q == q:
                assert hits(table, Q).count(0) == q-1
    k, target = 3, (5, 3, 6)
    neighbor = (target[0] ^ 1, *target[1:])
    values = field_values(target)
    cases = {}
    exact = [single_symbol(t) for t in values]
    cases['sound'] = decode_control(exact, 4, k, 8, {target})
    mixed = [two_symbols(t) for t in values]
    cases['two targets'] = decode_control(mixed, 4, k, 8, {target, neighbor})
    noisy = [single_symbol(t ^ int(z in {2, 5})) for z, t in enumerate(values)]
    # Vary the reporting rates and verify the corrupt sites hit the true word.
    for z in (1, 7):
        noisy[z][z-1] = None
    assert sum(hits(row, 4)[u] for row, u in zip(noisy, values)) == 4
    # A second polynomial clears the soft cutoff on the corrupt observations.
    # Original-word verification is needed to distinguish it from the target.
    cases['noise/abstention'] = decode_control(noisy, 4, k, 16, {target, (7, 1, 5)})
    blind = [[0]*(q-1) for _ in range(q)]
    assert all(sum(scores(row, 4)) == 0 for row in blind)
    cases['blind constant'] = decode_control(blind, 4, k, 14, set())
    total, attained, subsets = map(sum, zip(*local))
    print(f'{total:,} deterministic inner tables, {attained:,} nonempty equality cases, '
          f'{subsets} maximal sound rates over all nonempty symbol subsets.')
    print(f'GF(8), projection width two; each formal list and score cutoff checked against '
          f'all {q**k} polynomials. (Degree, Hasse conditions, roots, recovered)')
    for label, result in cases.items():
        print(label, result)


if __name__ == '__main__':
    main()
