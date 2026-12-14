"""Test the rare collision lower bound independently of polynomial truncation.

The complete four-letter oracle has a degenerate close relation. The larger
tests count close pairs on an actual cubic graph and keep the private index.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import asin, cos, sin, sqrt

import numpy as np


def times(x, y, q, poly):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x >= q:
            x ^= poly
    return z


def relation(q, poly):
    """Check the actual binary polar image cardinality at each displacement."""
    labels = []
    for a, h in product(range(q), repeat=2):
        labels.append(times(times(a, h, q, poly), a ^ h, q, poly))
    close = []
    for x in range(q * q):
        images = {labels[y ^ x] ^ labels[y] ^ labels[x] ^ labels[0] for y in range(q * q)}
        a, h = divmod(x, q)
        assert (len(images) < q) == (a == 0 or h == 0 or a == h)
        close.append(len(images) < q)
    index = np.arange(q * q)
    return np.array(close)[index[:, None] ^ index]


def dense_tables():
    """The slot (i,j) stands for private i and the whole graph label at j."""
    assert relation(2, 3).all()
    f = np.array(list(product(range(4), repeat=4)))
    shapes = [tuple(sorted(Counter(v).values())) for v in f]
    x = np.flatnonzero([len(s) == 4 for s in shapes])
    y = np.flatnonzero([s == (2, 2) for s in shapes])
    assert len(x) == 24 and len(y) == 36
    g = np.zeros((len(f), 17), complex)
    for i in range(4):
        g[np.arange(len(f)), 1 + 4 * i + f[:, i]] = np.exp(1j * (i + 2) * (1 + f[:, i])) / 2
    gen = g[:, :, None] * np.eye(17)[0] - np.eye(17)[0][:, None] * g[:, None, :].conj()
    theta = asin(1 / 16)
    u = turn(gen, theta)
    v = turn(gen, -theta)
    assert np.max(abs(u @ v - np.eye(17))) < 1e-13
    assert np.max(abs(u[:, :, 0] - cos(theta) * np.eye(17)[0] - sin(theta) * g)) < 1e-14
    assert (
        np.max(abs(np.linalg.norm(u - np.eye(17), ord=2, axis=(-1, -2)) - 2 * sin(theta / 2)))
        < 1e-13
    )

    # All four response coordinates are independently variable. Use differences
    # along each response alphabet, including functions of unpromised type.
    def check_degree(table):
        blocks = table.reshape((4,) * 4 + (17, 17))
        for degree in (2, 3):
            for coords in combinations(range(4), degree):
                layer = blocks
                for i in coords:
                    layer = np.diff(layer, axis=i)
                assert (np.max(abs(layer)) < 1e-14) == (degree == 3)

    check_degree(u)
    check_degree(v)
    print(
        "all functions",
        len(f),
        "promise",
        len(x),
        len(y),
        "inverse residual",
        np.max(abs(u @ v - np.eye(17))),
    )
    return f, x, y, gen


def turn(gen, theta):
    return np.eye(17) + sin(theta) * gen + (1 - cos(theta)) * (gen @ gen)


def norm(m):
    return np.linalg.norm(m, ord=2)


def trials():
    f, x, y, gen = dense_tables()
    rng = np.random.default_rng(7303)
    mask = f[x, None, :] != f[None, y, :]
    # A signed, asymmetric trial matrix. No optimizer or tight finite lower assumed.
    gamma = np.choose(mask.sum(axis=2), [0, 0, 1, -0.25, 0.0625]) * rng.uniform(
        0.5, 1.5, (len(x), len(y))
    )
    gamma /= max(norm(gamma * d) for d in mask.transpose(2, 0, 1))
    left, values, right = np.linalg.svd(gamma, full_matrices=False)
    a, b = left[:, 0], right[0]

    def commutator(u):
        blocks = gamma[:, :, None, None] * (u[x, None, :, :] - u[None, y, :, :])
        return norm(blocks.transpose(0, 2, 1, 3).reshape(len(x) * 17, len(y) * 17))

    kappa = commutator(gen)
    assert 0 < kappa <= 2 + 1e-11
    theta = asin(1 / 16)
    rho = max(commutator(turn(gen, t)) / abs(t) for t in (theta, -theta, 1.3))
    assert rho <= kappa + 1e-11

    # Reweight the input pairs by every domain and range relabeling.
    perms = list(permutations(range(4)))
    idx = np.array(
        [np.array(q)[f[:, p]] @ np.array([64, 16, 4, 1]) for p, q in product(perms, repeat=2)]
    )
    X, Y = idx[:, x], idx[:, y]
    for I, S in ((X, x), (Y, y)):
        assert all(set(np.unique(z, return_counts=True)[1]) == {len(I) // len(S)} for z in I.T)
    weights = gamma * a[:, None] * b
    assert abs(weights.sum() - values[0]) < 1e-12

    def score(u):
        inner = (u.conj() @ u.T).real
        return np.sum(weights * inner[X[:, :, None], Y[:, None, :]], axis=(1, 2))

    state = np.zeros((len(f), 3, 17), complex)
    state[:, 0, 0] = 1
    totals = np.zeros(len(f))
    start = sum(score(u) for u in state.transpose(1, 0, 2))
    progress = np.zeros_like(start)
    assert np.max(abs(start - values[0])) < 1e-12
    for _ in range(5):
        m = rng.normal(size=(51, 51)) + 1j * rng.normal(size=(51, 51))
        state = (state.reshape(-1, 51) @ np.linalg.qr(m)[0]).reshape(-1, 3, 17)
        # Third branch is skipped. The other two carry different signed angles.
        for c, t in enumerate((theta, -0.7)):
            u = state[:, c]
            cost = abs(t) * np.sum(abs(u) ** 2, axis=1)
            totals += cost
            next_state = (turn(gen, t) @ u[:, :, None])[:, :, 0]
            delta = score(u) - score(next_state)
            limit = 2 * np.sqrt((cost[X] @ (a * a)) * (cost[Y] @ (b * b)))
            assert np.min(limit - delta) > -1e-12
            progress += delta
            state[:, c] = next_state
    end = sum(score(u) for u in state.transpose(1, 0, 2))
    assert np.max(abs(start - end - progress)) < 1e-11
    cx, cy = totals[x].mean(), totals[y].mean()
    assert abs((totals[X] @ (a * a)).mean() - cx) < 1e-11
    assert abs((totals[Y] @ (b * b)).mean() - cy) < 1e-11
    assert 0 < progress.mean() <= 2 * sqrt(cx * cy)
    print("generator,turn,angles,drop", kappa, rho, cx, cy, progress.mean())


def first_plane():
    """Vary three positions over all 64 values, leave other positions fixed."""
    near = relation(8, 11)
    assert near.sum() == 64 * 22
    choices = np.array(list(product(range(64), repeat=2)))
    counts = Counter()
    for t in range(64):
        shifted = np.zeros((len(choices), 64), dtype=np.int64)
        shifted[:, 3:] = 1
        shifted[:, t] += 1
        for col in choices.T:
            shifted[np.arange(len(choices)), col] += 1
        counts.update(shifted.max(axis=1).tolist())
        direct = np.sum((shifted @ near) * shifted, axis=1)
        h = shifted.reshape(-1, 8, 8)
        diagonal = h[:, np.arange(8)[:, None], np.arange(8)[:, None] ^ np.arange(8)].sum(axis=1)
        by_symbols = sum(np.sum(w * w, axis=1) for w in (h.sum(axis=1), h.sum(axis=2), diagonal))
        ties = np.sum(shifted**2, axis=1)
        assert np.array_equal(direct, by_symbols - 2 * ties)
    assert sum(counts.values()) == 64**3 and counts[1] == 6
    print("three positions by maximum multiplicity", sorted(counts.items()))
    transversal = [8 * i + times(i, 2, 8, 11) for i in range(8)]
    assert near[np.ix_(transversal, transversal)].sum() == 8
    # This small field reverses the order in the large-parameter promise.
    assert near.mean() > 1 / 8


def large_plane():
    """Literal promised size, keeping aggregate weights instead of a full table."""
    q, k = 2**29, 8
    poly = q + 5
    # Degree 29 is prime. Check Frobenius and exclude both linear factors.
    t = 2
    for _ in range(29):
        t = times(t, t, q, poly)
    assert t == 2 and poly & 1 and poly.bit_count() % 2
    image = [(a, times(a, 2, q, poly)) for a in range(k)]
    for choice in (lambda a, b: a, lambda a, b: b, lambda a, b: a ^ b):
        assert len({choice(*z) for z in image}) == k
    assert 2**24 * k * (3 * q - 2) <= q * q
    # The map keeps a mod k and overwrites h by twice that symbol in the field.
    # There are k fixed points out of q², and the common labels have equal phases.
    common = k / q**2
    r, g, x, y = np.eye(4)
    p = sqrt(common) * g + sqrt(1 - common) * x
    z = sqrt(common) * g + sqrt(1 - common) * y
    assert abs(p @ z - common) < 1e-30

    def rotate(v, t):
        j = np.outer(v, r) - np.outer(r, v)
        return np.eye(4) + sin(t) * j + (1 - cos(t)) * (j @ j)

    for t in (asin(1 / 16), -asin(1 / 16), 1.3):
        assert norm(rotate(p, t) - rotate(z, t)) <= 2 * abs(t)
    print("promised q,k,C0,C1,overlap", q, k, (3 * q - 2) / q**2, 1 / k, common)


if __name__ == "__main__":
    trials()
    first_plane()
    large_plane()
