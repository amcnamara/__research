"""Exact finite controls on the repeated pinned 341/342 spin model."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import ceil, log, log1p


A = 341
PROBE_TOTAL = A * (3 * A + 2)


def probe(t, u):
    return (A + (u == 1)) * (A + (u == (-t) % 3))


def repetition(n):
    initial = ceil((n + 4) * log(2) / log1p(1 / A))
    r = initial
    def passes(k):
        return (1 << (n + 4)) * A ** k <= (A + 1) ** k
    while not passes(r):
        r += 1
    while passes(r - 1):
        r -= 1
    return r


def clauses(p, kind):
    # Positions are t followed by p-1 ordinary bits. A signed integer is a literal.
    default = [(1, -i) for i in range(2, p + 1)]
    if kind == "unique":
        active = [(i,) for i in range(2, p + 1)]
    elif kind == "absent":
        active = [(2,), (-2,)]
    else:
        active = [tuple(range(2, p + 1))]
    body = default + [(-1, *c) for c in active]
    for i in range(p + 1, 2 * p + 1):
        body.extend([(1, -i), (-1, i)])
    return body


def violation(word, constraints):
    def literal(i):
        at = (word >> (abs(i) - 1)) & 1
        return at if i > 0 else 1 - at
    return sum(not any(literal(i) for i in c) for c in constraints)


def check_model(p, kind):
    n = 2 * p
    body = clauses(p, kind)
    violations = [violation(word, body) for word in range(1 << n)]
    satisfying = [word for word, v in enumerate(violations) if v == 0]
    assert [w for w in satisfying if w % 2 == 0] == [0]
    expected = {"unique": 1, "absent": 0, "multiple": (1 << (p - 1)) - 1}
    assert len(satisfying) == 1 + expected[kind]
    r = repetition(n)
    f, g = A ** r, (A + 1) ** r
    m = max(violations)
    # All returned masses below have common scale g**m.
    scale = g ** m
    weights = [f ** v * g ** (m - v) for v in range(m + 1)]
    total = sum(weights[v] for v in violations)
    active = sum(weights[v] for word, v in enumerate(violations) if word % 2)
    if kind == "absent":
        assert 17 * active <= total
    else:
        assert 33 * active >= 16 * total
    if kind == "unique":
        assert 16 * total <= 33 * scale
    assert 16 * total <= 17 * scale * len(satisfying)
    joint = [sum(weights[v] * probe(word & 1, u) for word, v in enumerate(violations))
             for u in range(3)]
    assert sum(joint) == PROBE_TOTAL * total
    assert joint[2] == A * (A * total + active)

    # Fair race: use 2 |S| scale as the common numerator denominator for one trial.
    for word, v in enumerate(violations):
        if v:
            coin_numerator = (1 << n) * weights[v]
            assert 16 * coin_numerator <= scale
            assert coin_numerator // (1 << n) == weights[v]
        else:
            assert scale == weights[v]
    assert total >= len(satisfying) * scale

    # All default-start blocks except ones covering the whole selector/clone set.
    locks = 1 + sum(1 << j for j in range(p, 2 * p))
    tests = 0
    for block in range(1 << n):
        if block & locks == locks:
            continue
        h = Counter((word % 2, violations[word]) for word in range(1 << n)
                    if word & ~block == 0 and word != 0)
        sums = [sum(count * weights[v] for (t, v), count in h.items() if t == branch)
                for branch in (0, 1)]
        for fixed in (None, 0, 1, 2):
            raw = [1, 1] if fixed is None else [probe(t, fixed) for t in (0, 1)]
            outside = sums[0] * raw[0] + sums[1] * raw[1]
            # Compare even against default mass alone, a stronger bound than the probability.
            # Cancel g from its scale, avoiding a second high-precision multiplication.
            assert outside <= (2 * p + 5 * (1 << p)) * weights[1] * raw[0]
            tests += 1
    return tests, len(violations), r


def affine_controls():
    # Direct independent comparison with pivot/free-coordinate sampling on three input bits.
    trials = 0
    for rows in product(range(1, 8), repeat=2):
        for rhs in product(range(2), repeat=2):
            reduced = {}
            inconsistent = False
            for a, b in zip(rows, rhs):
                for pivot in sorted(reduced, reverse=True):
                    if a & (1 << pivot):
                        c, d = reduced[pivot]
                        a, b = a ^ c, b ^ d
                if a:
                    reduced[a.bit_length() - 1] = (a, b)
                elif b:
                    inconsistent = True
            free = [j for j in range(3) if j not in reduced]
            words = []
            if not inconsistent:
                for coordinates in product(range(2), repeat=len(free)):
                    x = sum(v << j for v, j in zip(coordinates, free))
                    for pivot, (a, b) in sorted(reduced.items()):
                        x |= (b ^ ((a & x).bit_count() & 1)) << pivot
                    words.append(x)
            direct = [x for x in range(8)
                      if all((a & x).bit_count() % 2 == b for a, b in zip(rows, rhs))]
            assert sorted(words) == direct
            trials += 1
    return trials


def cluster_controls():
    # For each bond subset condition on its endpoint equations and independently
    # enumerate the conditional colors. Use r=1 here so a full exact sweep is cheap.
    q = Fraction(341, 342)
    tested = 0
    for n, edges in [(3, list(combinations(range(3), 2))),
                     (4, [(0, 1), (1, 2), (2, 3), (0, 3)])]:
        words = range(1 << n)
        agrees = {w: sum(1 << j for j, (u, v) in enumerate(edges)
                         if (w >> u ^ w >> v) & 1 == 0) for w in words}
        def field(w, yes):
            return q if yes and w % 2 == 0 else 1
        reference = {}
        for yes in [False, True]:
            pi = [q ** (2 * (len(edges) - agrees[w].bit_count())) * field(w, yes) for w in words]
            norm = sum(pi)
            pi = [p / norm for p in pi]
            selected = sum(pi[1::2])
            assert selected == (1 / (1 + q) if yes else Fraction(1, 2))
            incoming = [0 for _ in words]
            for w in words:
                row = [0 for _ in words]
                open_bits = agrees[w]
                while True:
                    num = open_bits.bit_count()
                    chance = (1 - q ** 2) ** num * q ** (2 * (agrees[w].bit_count() - num))
                    compatible = [z for z in words if open_bits & ~agrees[z] == 0]
                    h = sum(field(z, yes) for z in compatible)
                    for z in compatible:
                        row[z] += Fraction(field(z, yes), h) * chance
                    if not open_bits:
                        break
                    open_bits = (open_bits - 1) & agrees[w]
                assert sum(row) == 1 and sum(row[1::2]) == selected
                for j in words:
                    incoming[j] += pi[w] * row[j]
                quotient = tuple(row[j] + row[j ^ ((1 << n) - 1)] for j in words if not j % 2)
                if yes:
                    assert quotient == reference[w]
                else:
                    reference[w] = quotient
                tested += 1
            assert incoming == pi
    return tested


def expander_controls():
    # The exponents of q^r directly check the change when flipping a whole component.
    checks = 0
    for n, edges in [(6, [(i, j) for i in range(3) for j in range(3, 6)]),
                     (8, [(i, i ^ (1 << j)) for i in range(8) for j in range(3)
                          if i < (i ^ (1 << j))])]:
        for w in range(1 << n):
            size = w.bit_count()
            if size * 2 >= n or w % 2 == 0:
                continue
            component = 1
            old = 0
            while old != component:
                old = component
                for i, j in edges:
                    if w >> i & w >> j & 1 and ((component >> i | component >> j) & 1):
                        component |= 1 << i | 1 << j
            boundary = sum((component >> i ^ component >> j) & 1 for i, j in edges)
            def v_yes(z):
                return 2 * sum((z >> i ^ z >> j) & 1 for i, j in edges) + (z % 2 == 0)
            assert v_yes(w) - v_yes(w ^ component) == 2 * boundary - 1 >= boundary
            checks += 1
    return checks


def orbit_controls():
    tests = 0
    for n in (3, 4):
        support = (1 << n) - 1
        for case in range(22):
            body = [(1,)] if case % 2 else []
            for bit in range(n):
                triple = tuple((bit + k) % n + 1 for k in range(3))
                if case & (1 << bit):
                    body.append(triple)
                    if case % 3:
                        body.append(tuple(-t for t in triple))
            if case % 5 == 0:
                body.append((1, -2))
            # Assemble scaled coefficients directly from local falsifying patterns.
            coefficients = Counter()
            for clause in body:
                scope = sum(1 << (abs(t) - 1) for t in clause)
                false = sum(1 << (abs(t) - 1) for t in clause if t < 0)
                for a in range(1 << n):
                    if not a & (support ^ scope):
                        coefficients[a] += (1 << (n - len(clause))) * (-1) ** ((false & a).bit_count())
            for h in range(1 << n):
                predicted = bool(h & 1) and all(
                    (h & a).bit_count() % 2 == 0 for a, c in coefficients.items() if a > 1 and c)
                diffs = {violation(x ^ h, body) - violation(x, body) for x in range(0, 1 << n, 2)}
                assert predicted == (bool(h & 1) and len(diffs) == 1)
                if predicted:
                    assert next(iter(diffs)) * (1 << n) == -2 * coefficients[1]
                tests += 1
    return tests


if __name__ == "__main__":
    assert all(sum(probe(t, u) for u in range(3)) == PROBE_TOTAL for t in (0, 1))
    cases = [check_model(p, kind) for p in (2, 3) for kind in ("unique", "absent", "multiple")]
    print(f"{sum(x[0] for x in cases)} exact default-block transitions, "
          f"{sum(x[1] for x in cases)} Boolean race masses, "
          f"6 complete stationary probes, repetitions {sorted({x[2] for x in cases})}, "
          f"{affine_controls()} consistent/inconsistent affine systems, "
          f"{cluster_controls()} exact cluster rows, {expander_controls()} minority flips, "
          f"{orbit_controls()} translation tests")
