"""Paired trit decisions, four projective directions and both signed lifts."""

from collections import Counter
from itertools import combinations, product

from checking_affine_ternary_words_before_and_after_rejoining import (
    Field,
    Random,
    Selector,
    affine,
    calls,
    controls,
    crossed,
    force,
    image,
    manifest,
    order,
    packet,
    printed_rows,
    probe,
    read,
    score,
    shifted,
    solve,
    transformed,
    truth,
)
from keeping_a_second_exterior_reading_on_a_short_ternary_cycle import joint, plane
from keeping_a_second_exterior_reading_on_a_short_ternary_cycle import read as both

ALL = set(product(range(3), repeat=2))


def pins(n, g, h, e, r, D, seed):
    B = crossed(manifest(n)[0], g, h)
    d = D.copy()
    d[g], d[h] = D[h], D[g]
    T = affine(B, (g, h), d)
    C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    return C, tuple(
        [K[9 * u + 3 * ((x + 2 * (u % 2)) % 3) + 1] for x in range(3)] for u in (e, r)
    )


def charges(C, s=0):
    n = len(C)
    T = [s] + [0] * (n - 1)
    D = {}
    for i, x in enumerate(C):
        D[2 * i] = (-T[(i + 1) % n] - x) % 3
        D[2 * ((i - 1) % n) + 1] = (x - T[i] - T[(i + 1) % n]) % 3
    return D


def separated(m):
    n = 6 * m
    j = 3 * m - 1
    return (
        n,
        0,
        1,
        2 * j,
        2 * n - 3,
        charges([0] * (3 * m) + [1] * (3 * m)),
        ALL - {(0, 1)},
    )


def eight(n):
    return (
        n,
        0,
        8,
        4,
        12,
        charges([0] * 4 + [1, 1] + [2] * (n - 6), 1),
        ALL if n % 3 == 1 else ALL - {(1, 0)},
    )


def far(n):
    assert n % 3
    return (
        n,
        0,
        1,
        2 * (n // 2 - 1),
        2 * n - 1,
        {i: (1, -1)[i % 2] for i in range(2 * n)},
        {(0, 0), (2, 1), (0, 2), (1, 2), (2, 2)},
    )


def independent(n, rng):
    d = n // 4
    return (
        n,
        0,
        4 * d,
        2 * d + 1,
        6 * d + 1,
        charges([rng.randrange(3) for _ in range(n)], rng.randrange(3)),
        ALL,
    )


def check(n, g, h, e, r, D, E):
    U = order(n)
    J = joint(U, D, (e, r), g, h)
    assert set(J) == E
    for a, b in ((0, 1), (1, 0), (1, 1), (1, 2)):
        c = Counter([e] * a + [r] * b + [g, h] * (a + b))
        assert {0, 1, 2} == {(a * x + b * y) % 3 for x, y in E} == set(image(U, D, c))
    if n <= 9:
        W = list(truth(n, D))
        assert E == {tuple((X[i] + X[g] + X[h]) % 3 for i in (e, r)) for X in W}
        return len(W)


def direct():
    # Check projected images against unrestricted conservation enumeration.
    R = Random(1796)
    counts = Counter()
    for n in range(5, 10):
        for _ in range(55):
            g, h, e, r = R.sample(range(2 * n), 4)
            D = charges([R.randrange(3) for i in range(n)], R.randrange(3))
            U = order(n)
            A = joint(U, D, (e, r), g, h)
            W = {tuple((X[i] + X[g] + X[h]) % 3 for i in (e, r)) for X in truth(n, D)}
            assert set(A) == W
            B = plane(U, D, (e, r), g, h)
            if B:
                assert set(B) == W == ALL
            counts[len(A), bool(B)] += 1
    print("independent direct", sum(counts.values()), sorted(counts.items()))
    # Check the plane test directly against all six selected sites.
    for n in range(6, 11):
        for _ in range(50):
            from keeping_a_second_exterior_reading_on_a_short_ternary_cycle import (
                markers,
            )

            points = R.choices(sorted(ALL), k=n)
            w = R.choices([0, 0, 1], k=n)

            def works(C, points=points, w=w):
                for a in (0, 1):
                    (x, y), (u, v), (s, t) = [points[k] for k in C[a::2]]
                    if (
                        not any(w[k] for k in C[1 - a :: 2])
                        and ((u - x) * (t - y) - (v - y) * (s - x)) % 3
                    ):
                        return True
                return False

            assert bool(markers(points, w)) == any(
                works(C) for C in combinations(range(n), 6)
            )
    print("marker checks", 250)
    for m in range(2, 54):
        check(*separated(m))
    for n in range(8, 101):
        check(*eight(n))
        if n % 3:
            check(*far(n))
    print("pair lists", 52, 93, 62)
    for _ in range(370):
        gaps = [R.randrange(8, 41) for i in range(4)]
        n = sum(gaps)
        W = [2 * sum(gaps[:i]) + R.randrange(2) for i in range(4)]
        R.shuffle(W)
        g, h, e, r = W
        D = charges([R.randrange(3) for i in range(n)], R.randrange(3))
        assert set(plane(order(n), D, (e, r), g, h)) == ALL
    print("spaced planes", 370)


def actual():
    markers = []
    cases = [
        (8, 0, 1, 2, 13, shifted(8), {(0, 0), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)}),
        (
            8,
            0,
            1,
            11,
            13,
            dict.fromkeys(range(16), 0),
            {(0, 0), (1, 0), (1, 1), (2, 0), (2, 2)},
        ),
        far(8),
        eight(8),
        eight(10),
        separated(2),
        separated(8),
        separated(25),
        independent(64, Random(82)),
        independent(224, Random(91)),
    ]
    for n, g, h, e, r, D, E in cases:
        count = check(n, g, h, e, r, D, E)
        for seed in (37, 38):
            C, (a, b) = pins(n, g, h, e, r, D, seed)
            assert len(C) == 90 * n
            primary = []
            if n <= 12 and any(D.values()):
                for key in a + b:
                    W = read(C, key, backend=solve)
                    assert W and score(C, W) == 0
            for i, j in sorted(ALL):
                log = []
                W = both(C, (a[i], b[j]), log, try_plane=True)
                assert log and log[-1][1] == len(E)
                primary.append(log[0][1])
                if (i, j) not in E:
                    assert W is False
                    continue
                assert W and score(C, W) == 0
                V = W | {len(W) + k: 0 for k in range(1, 5)}
                parent = force(C, a[i])
                assert [score(force(parent, B), V) for B in b] == [
                    int(k != j) for k in range(3)
                ]
                if n == 12 and (i, j) == (0, 0):
                    A = Selector(V, force(parent, b[j]), seed - 37)
                    u = 2 * len(V)
                    assert A.variables[u : u + 2] == bytes((38 - seed, seed - 37))
                    probe(Field(A.Q), A)
                    markers.append(A.variables[u + 1])
            assert len(set(primary)) == 1
            if n in (64, 224):
                assert all(primary)
            if n == 10:
                assert not any(primary)
            print(
                "printed",
                len(C),
                seed,
                a,
                b,
                sorted(ALL - E),
                count,
                primary[0],
                flush=True,
            )
    calls(packet(), markers)


if __name__ == "__main__":
    controls()
    direct()
    actual()
