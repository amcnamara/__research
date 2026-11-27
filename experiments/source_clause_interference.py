"""Exact eighth-turn IQP controls in Z[zeta_16], with independent truth-space sums."""

from itertools import product


ZERO = (0,) * 8


def root(exponent):
    index = exponent % 16
    return tuple((1 if index < 8 else -1) if i == index % 8 else 0 for i in range(8))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, factor):
    return tuple(factor * x for x in a)


def multiply(a, b):
    out = [0] * 8
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i+j) % 8] += x*y if i+j < 8 else -x*y
    return tuple(out)


def conjugate(v):
    return (v[0],) + tuple(-v[8-i] for i in range(1, 8))


def chi(mask, word):
    return (-1) ** ((mask & word).bit_count() % 2)


def walsh_masses(n, masks, angles, initial=0):
    data = [root(sum(p*chi(u, x) for u, p in zip(masks, angles))) for x in range(1 << n)]
    step = 1
    while step < len(data):
        for base in range(0, len(data), 2*step):
            for i in range(base, base+step):
                a, b = data[i], data[i+step]
                data[i], data[i+step] = add(a, b), add(a, scale(b, -1))
        step *= 2
    return [multiply(data[y ^ initial], conjugate(data[y ^ initial])) for y in range(1 << n)]


def measured_moment(masses, s):
    out = ZERO
    for y, mass in enumerate(masses):
        out = add(out, scale(mass, chi(s, y)))
    return out


def cycle_numerator(masks, angles, groups, s):
    # Cosines and i*sines below are scaled by two. The final denominator
    # is therefore 2**len(visible).
    visible = [j for j, u in enumerate(masks) if chi(s, u) == -1]
    total = ZERO
    for bits in range(1 << len(visible)):
        syndrome = [0] * (max(groups) + 1)
        term = root(0)
        for pos, j in enumerate(visible):
            selected = (bits >> pos) & 1
            if selected:
                syndrome[groups[j]] ^= masks[j]
            plus = root(2*angles[j])
            minus = root(-2*angles[j])
            term = multiply(term, add(plus, scale(minus, -1 if selected else 1)))
        if not any(syndrome):
            total = add(total, term)
    return total, 1 << len(visible)


def moment_checks():
    cases = 0
    # The exact physical Walsh mass is scaled by 4**n.
    for angles in product((0, 1, 2), repeat=4):
        n, masks = 3, [1, 3, 5, 7]
        actual = walsh_masses(n, masks, angles, initial=1)
        groups = [0, 1, 0, 1]
        group_masses = [
            walsh_masses(n, [u for u, g in zip(masks, groups) if g == b],
                         [p for p, g in zip(angles, groups) if g == b])
            for b in range(2)
        ]
        for s in range(8):
            value, denom = cycle_numerator(masks, angles, [0]*4, s)
            assert scale(measured_moment(actual, s), denom) == scale(value, 4**n * chi(s, 1))
            value, denom = cycle_numerator(masks, angles, groups, s)
            grouped = multiply(measured_moment(group_masses[0], s), measured_moment(group_masses[1], s))
            assert scale(grouped, denom) == scale(value, 4**(2*n))
            cases += 2
    return cases


def exact_pin_checks():
    # Deliberately use angles q*pi/16, finer than the claimed pi/8 threshold.
    masks = (1, 3, 7)
    cases = 0
    for q in product(range(16), repeat=3):
        for bit in (0, 1):
            exact = all((sum(p*chi(u, x) for p, u in zip(q, masks)) - 8*bit) % 16 == 0 for x in range(8))
            equations = (sum(q) - 8*bit) % 16 == 0 and all(
                ((-2)**t.bit_count() * sum(p for p, u in zip(q, masks) if t & ~u == 0)) % 16 == 0
                for t in range(1, 8)
            )
            assert exact == equations
            if exact:
                assert all(p % 2 == 0 for p in q)
            cases += 1
    return cases


def antipodal_pairs(masks, angles, outside, target):
    buckets = [[] for _ in range(16)]
    for w in range(8):
        exponent = sum(p*chi(u, w | outside) for u, p in zip(masks, angles))
        buckets[(exponent + 8*((target & w).bit_count() % 2)) % 16].append(w)
    if any(len(buckets[i]) != len(buckets[i+8]) for i in range(8)):
        return None
    return [(w, v) for i in range(8) for w, v in zip(buckets[i], buckets[i+8])]


def pairs_hold(pairs, masks, angles, outside, target):
    return all(
        (sum(p*((chi(u, w | outside) - chi(u, v | outside)) // 2) for u, p in zip(masks, angles))
         - 4*(1 + ((target & (w ^ v)).bit_count() % 2))) % 8 == 0
        for w, v in pairs
    )


def solve_congruences(rows, rhs, width, modulus=8):
    """Solve a linear system over a power of two, retaining one assignment."""
    if modulus == 1 or not rows:
        return [0] * width
    pivot = next(((r, j) for r, row in enumerate(rows) for j, v in enumerate(row) if v % 2), None)
    if pivot is None:
        if any(v % 2 for v in rhs):
            return None
        return solve_congruences([[v // 2 for v in row] for row in rows],
                                 [v // 2 for v in rhs], width, modulus // 2)
    i, j = pivot
    inverse = pow(rows[i][j], -1, modulus)
    others = [k for k in range(width) if k != j]
    coefficients = [rows[i][k] * inverse % modulus for k in others]
    target = rhs[i] * inverse % modulus
    reduced_rows, reduced_rhs = [], []
    for r, row in enumerate(rows):
        if r != i:
            reduced_rows.append([(row[k] - row[j]*coef) % modulus for k, coef in zip(others, coefficients)])
            reduced_rhs.append((rhs[r] - row[j]*target) % modulus)
    rest = solve_congruences(reduced_rows, reduced_rhs, width-1, modulus)
    if rest is None:
        return None
    recovered = (target - sum(t*v for t, v in zip(coefficients, rest))) % modulus
    return rest[:j] + [recovered] + rest[j:]


def synthesis_checks():
    tested = 0
    for x, y, rhs_one, rhs_two in product(range(4), repeat=4):
        rows = [[2*x, y], [y-2, x+2]]
        rhs = [rhs_one, rhs_two]
        answer = solve_congruences(rows, rhs, 2)
        def works(p):
            return all((sum(a*b for a, b in zip(row, p))-target) % 8 == 0 for row, target in zip(rows, rhs))
        exists = any(works(p) for p in product(range(8), repeat=2))
        assert (answer is not None) == exists and (answer is None or works(answer))
        tested += 1

    # Synthesize one common set of angles from both exterior patterns. Also
    # constrain the first gate to be an odd eighth-turn and tie all the gates.
    masks = [u for u in range(16) if chi(3, u) == -1]
    rows, rhs = [], []
    for exterior in (0, 8):
        pairs = antipodal_pairs(masks, [1] * len(masks), exterior, target=1)
        for w, v in pairs:
            rows.append([(chi(u, w | exterior)-chi(u, v | exterior)) // 2 for u in masks])
            rhs.append(4*(1+((w ^ v) & 1)))
    for i in range(1, len(masks)):
        rows.append([int(j == i)-int(j == 0) for j in range(len(masks))])
        rhs.append(0)
    rows.append([4] + [0]*(len(masks)-1))
    rhs.append(4)
    answer = solve_congruences(rows, rhs, len(masks))
    assert answer is not None and len(set(answer)) == 1 and answer[0] % 2 == 1
    observed = walsh_masses(4, masks, answer, initial=1)
    assert add(observed[0], observed[8]) == ZERO
    assert solve_congruences(rows + [rows[-1]], rhs + [0], len(masks)) is None
    return tested, answer[0]


def local_checks():
    masks = [u for u in range(16) if chi(3, u) == -1]
    assert len(masks) == 8 and max(u.bit_count() for u in masks) == 3
    p = [1] * len(masks)
    masses = walsh_masses(4, masks, p, initial=1)
    for word, mass in enumerate(masses):
        numerator = 9 if word == 1 else 1 if chi(3, word) == -1 else 0
        assert mass == scale(root(0), 16*numerator)
    for outside in (0, 8):
        pairs = antipodal_pairs(masks, p, outside, target=1)
        assert pairs is not None and len(pairs) == 4
        assert pairs_hold(pairs, masks, p, outside, target=1)

    p = [1, 2, 2, 1, -3]
    scopes = ([1, 2, 3, 4, 5], [1, 10, 3, 4, 5])
    rows = 0
    for masks in scopes:
        masses = walsh_masses(4, masks, p)
        for target in range(8):
            passes = []
            for outside in (0, 8):
                pairs = antipodal_pairs(masks, p, outside, target)
                passes.append(pairs is not None)
                if pairs is not None:
                    assert len(pairs) == 4 and pairs_hold(pairs, masks, p, outside, target)
                rows += 1
            forbidden_mass = add(masses[target], masses[target | 8])
            assert (forbidden_mass == ZERO) == all(passes)
            if target == 0:
                assert passes == ([True, True] if masks == scopes[0] else [True, False])
        if masks == scopes[0]:
            support = {w for w in range(8) if add(masses[w], masses[w | 8]) != ZERO}
            assert support == {2, 3, 4, 5, 6, 7}
            assert all(len({chi(s, w) for w in support}) == 2 for s in range(1, 8))
    # These sixteenth-turn rotations have even total exponent on every Walsh
    # word, so their phases lie in the same exact zeta_16 ring used above.
    finer = [-2, -2, 0, -7, -3, 3, -3]
    phases = [sum(p*chi(u, w) for u, p in enumerate(finer, 1)) for w in range(8)]
    assert phases == [4*t-14 for t in (0, 4, 1, 2, 5, 3, 6, 7)]
    support = set()
    for y in range(8):
        amplitude = ZERO
        for w, exponent in enumerate(phases):
            amplitude = add(amplitude, scale(root(exponent // 2), chi(y, w)))
        if amplitude != ZERO:
            support.add(y)
    assert support == set(range(1, 8))
    for turn in range(8):
        actual = walsh_masses(3, [1, 3, 5, 7], [-turn, turn, turn, turn])
        # 64*cos^2(2*theta) = 32 + 16*zeta^(4p) + 16*zeta^(-4p).
        expected = add(scale(root(0), 32), scale(add(root(4*turn), root(-4*turn)), 16))
        assert actual[0] == expected
    return rows + 2


if __name__ == "__main__":
    print(f"Verified {exact_pin_checks()} finer-angle parity congruence tests.")
    print(f"Verified {moment_checks()} exact coherent and grouped moment expansions.")
    linear, turn = synthesis_checks()
    print(f"Verified {linear} modular solvers against exhaustive solutions; synthesized tied angle {turn}*pi/8.")
    print(f"Verified {local_checks()} exterior-row tests, the eighth-turn threshold, and exact six- and seven-word OR supports.")
