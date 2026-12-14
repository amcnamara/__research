"""Check the crossing tail charge and compress only changed intervals.

Keep true states and their Grams outside the conversion interface.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import lcm

import numpy as np
from changing_the_wire_order_between_compressed_dense_scores import rotate
from compressing_many_dense_sign_phases_under_a_true_state_tail_bound import (
    State,
    mul,
    span,
    tr,
)


def local_step(state, i, j, tau, stats):
    """Zero-based, with i < n-1. Include identity stages to prepare a prefix."""
    assert 0 <= i <= j < state.n and i < state.n - 1 and tau > 0
    raw = rotate(state, i, j)
    assert raw.norm == state.norm and raw.bond <= 4 * state.bond
    env = raw.l[i]
    carry = [[F(t == u) for u in range(len(env))] for t in range(len(env))]
    pairs = raw.pairs.copy()
    boundary = max(i + 1, j)
    for cut in range(i, boundary):
        old = pairs[cut]
        matrix = mul(carry, old[0]) + mul(carry, old[1])
        gram = mul(mul(matrix, raw.r[cut + 1]), tr(matrix))
        b = len(env)
        metric = [row + [0] * b for row in env] + [[0] * b + row for row in env]
        keep, h = span(metric, gram, tau, stats)
        env = mul(tr(keep), mul(metric, keep))
        pairs[cut] = (keep[:b], keep[b:])
        carry = mul(h, matrix)
        stats["cuts"] += 1
    pairs[boundary] = tuple(mul(carry, old) for old in pairs[boundary])
    ans = State(pairs)
    assert ans.l[boundary] == env
    assert ans.norm >= F(1, 4)
    return ans


def height(state):
    h = 0
    for pair in state.pairs:
        values = [F(x) for matrix in pair for row in matrix for x in row]
        den = lcm(*(x.denominator for x in values))
        h += max(den, max(abs(int(den * x)) for x in values)).bit_length()
    return h


def convert(state, order, target, tau):
    """A supplied chain and its original label map, without a target state."""
    n = state.n
    assert len(order) == len(target) == len(set(order)) == n and set(order) == set(target)
    stats = {"cuts": 0, "lost": 0, "discarded": 0, "power": 0}
    order = list(order)
    for i, u in enumerate(target[:-1]):
        j = order.index(u)
        state = local_step(state, i, j, tau, stats)
        order.insert(i, order.pop(j))
    return state, tuple(order), stats


def gram(X, S):
    W = X.transpose([*S, *sorted(set(range(X.ndim)) - set(S))])
    V = W.reshape(np.prod(W.shape[: len(S)]), -1)
    return V @ V.T


def spectracheck(X, r, s, d):
    """Compare the actual reduced matrices with independent templates."""
    a, b, c, h = X.shape
    assert a == d and b == d * r and c == (d + 1) * s and h == (d + 1) * r * s
    G, H, U = [gram(X, S) for S in ((0, 1), (0, 2), (3,))]
    v = np.eye(d, dtype=np.int64).ravel()
    z = np.eye(d, d + 1, dtype=np.int64).ravel()
    g = np.eye(d * d, dtype=int) + (d + 3) * np.outer(v, v)
    h = np.eye(d * (d + 1), dtype=int) + (d + 2) * np.outer(z, z)
    assert np.array_equal(G, s * np.kron(g, np.eye(r, dtype=int)))
    assert np.array_equal(H, r * np.kron(h, np.eye(s, dtype=int)))
    assert np.array_equal(U, np.diag([2 * (d + 1)] * (d * r * s) + [d] * (r * s)))
    # Leading basis vectors on AB and AC belong to independent index pairs.
    p = np.kron(v.reshape(-1, 1), np.eye(r, dtype=int)).reshape(a, b, r)
    q = np.kron(z.reshape(-1, 1), np.eye(s, dtype=int)).reshape(a, c, s)
    overlap = np.einsum("abi,acj->icjb", p, q).reshape(r * c, s * b)
    assert np.array_equal(overlap.T @ overlap, np.eye(s * b, dtype=int))
    assert d >= 2
    m = int((X**2).sum())
    losses = (m - r * s * ((d + 3) * d + 1), m - r * s * ((d + 2) * d + 1), m - 2 * r * s * (d + 1))
    assert sum(losses[:2]) == losses[2]
    print("crossing", d, r, s, m, losses, "next", 2 * (d + 1))


def exact(d, r, s):
    X = np.zeros((d, d * r, (d + 1) * s, (d + 1) * r * s), dtype=np.int64)
    for a, i, j in product(range(d), range(r), range(s)):
        for z in range(d):
            X[a, a * r + i, z * s + j, (z * r + i) * s + j] += 1
            X[a, z * r + i, a * s + j, (z * r + i) * s + j] += 1
        X[a, a * r + i, d * s + j, (d * r + i) * s + j] += 1
    spectracheck(X, r, s, d)


def small(K, r, s):
    X = np.zeros((2, 3 * r, 3 * s, 3 * r * s), dtype=np.int64)
    entries = [
        (0, 0, 0, 0, K * K),
        (1, 1, 0, 0, 1),
        (1, 0, 1, 0, 1),
        (0, 2, 0, 1, K),
        (0, 0, 2, 2, 2 * K),
    ]
    for i, j in product(range(r), range(s)):
        for a, b, c, h, z in entries:
            X[a, b * r + i, c * s + j, (h * r + i) * s + j] = z
    for side, w, t, v in ((1, 1, 4, r), (2, 4, 1, s)):
        M = gram(X, (0, side))
        L = np.zeros((6, 6), dtype=np.int64)
        L[0, 0] = K**4 + t * K * K
        L[0, 4] = L[4, 0] = K * K
        L[4, 4] = L[3, 3] = 1
        L[2, 2] = w * K * K
        assert np.array_equal(M, (r * s // v) * np.kron(L, np.eye(v, dtype=int)))
        assert int(L[0, 0]) - int(L[0, 4]) ** 2 == t * K * K > 0
    assert np.array_equal(gram(X, (3,)), np.diag(np.repeat([K**4 + 2, K * K, 4 * K * K], r * s)))
    assert 4 * r * s < K**4 + 2
    print("small", K, r, s, "loss", 5 * K * K, "of", K**4 + 5 * K * K + 2)


def audit_schedules(n):
    total = 0
    for target in permutations(range(n)):
        order = list(range(n))
        for i, u in enumerate(target[:-1]):
            inv = [v for v in range(u) if v not in target[:i]]
            j = order.index(u)
            order.insert(i, order.pop(j))
            paid = order[i + 1 : j]
            assert paid == inv[:-1]
            for k, p in enumerate(paid, i + 2):
                assert set(order[:k]) == set(target[: i + 1]) | set(range(p + 1))
            total += 1 + len(paid)
    print("schedule", n, total)


def chain(entries, n):
    # One term per distinct original word, shortened by common prefixes.
    pairs = []
    prev = [0]
    for i in range(n):
        nxt = sorted({x % (2 ** (i + 1)) for x in entries}) if i < n - 1 else [0]
        blocks = []
        for bit in (0, 1):
            block = [[0] * len(nxt) for _ in prev]
            for a, x in enumerate(prev):
                y = x + (bit << i)
                if i == n - 1:
                    block[a][0] = entries.get(y, 0)
                elif y in nxt:
                    block[a][nxt.index(y)] = 1
            blocks.append(block)
        pairs.append(tuple(blocks))
        prev = nxt
    return State(pairs)


def physical(entries, n, order):
    return {sum(((x >> u) & 1) << i for i, u in enumerate(order)): y for x, y in entries.items()}


def check_order(extra, tau, K, test_old=True):
    from changing_the_wire_order_between_compressed_dense_scores import convert as full

    n = extra + 6
    old = tuple(range(n))
    goal = (5,) + old[6:] + (4, 0, 2, 1, 3)
    entries = {5 * z + 48 * b: K if z < 2 else 1 for z in range(3) for b in range(2)}
    entries = {x: F(y, 2 * K) for x, y in entries.items()}
    src = chain(entries, n)
    assert src.norm == 1 + F(1, 2 * K * K)
    dst = physical(entries, n, goal)
    # Read out the losses with literal flattenings of the independent amplitudes.
    acc = 0
    for i in range(1, extra + 2):
        now = goal[:i] + tuple(u for u in old if u not in goal[:i])
        coeff = physical(entries, n, now)
        # Group only nonzero rows and columns.
        cut = 1 << (i + 2)
        rows = sorted({x % cut for x in coeff})
        cols = sorted({x // cut for x in coeff})
        W = np.array([[int(coeff.get(a + cut * b, 0) * 2 * K) for b in cols] for a in rows])
        assert np.array_equal(np.sort(np.diag(W @ W.T)), [1, 1, K * K, K * K, K * K, K * K])
        assert np.count_nonzero(W) == len(rows) == len(cols)
        acc += 2
    local, out, stat = convert(src, old, goal, tau)
    assert out == goal

    def error(state):
        return state.norm + src.norm - 2 * sum(y * state.amplitude(x) for x, y in dst.items())

    err = error(local)
    # In unnormalized squared units the old B cut costs 2/(4K²).
    old_uses = 0
    for i, u in enumerate(goal[:-1]):
        before = [v for v in old[:u] if v not in goal[:i]]
        old_uses += 1 in before[:-1]
    assert old_uses == extra + 2
    charge = F(2 * old_uses, 4 * K * K)
    assert err >= 0
    assert float(err) ** 0.5 <= 2 * tau * stat["cuts"] + float(charge) ** 0.5

    def measured(state):
        # Exact TV before Hadamards, against each correctly renamed output.
        return 1 - sum(
            min(y * y / src.norm, state.amplitude(x) ** 2 / state.norm) for x, y in dst.items()
        )

    if test_old:
        y, u, diag = full(src, old, goal, tau, tau)
        assert u == goal
        orig = diag["steps"] * (n - 1)
        assert measured(y) < F(1, 100)
    else:
        orig = None
    assert measured(local) < F(1, 100)
    print(
        "inserts",
        extra,
        tau,
        K,
        acc,
        "projections",
        stat["cuts"],
        orig,
        "discarded",
        stat["discarded"],
        "height",
        height(local),
        "TV",
        float(measured(local)),
    )


def quiet_suffix(k, K):
    # Reverse k product bits before a correlated six-bit suffix.
    # One nontrivial tail is repeated k-1 times by full sweeps.
    n = k + 6
    old = tuple(range(n))
    target = old[:k][::-1] + old[k:]
    entries = {(9 * z) << k: F(K if z < 2 else 1, 2 * K) for z in range(5)}
    k2 = 2 * K * K + 3
    mass = 0
    for j in range(1, 6):
        L = np.zeros((1 << j, 1 << (6 - j)), dtype=int)
        for x, v in entries.items():
            L[(x >> k) % (1 << j), x >> (k + j)] = int(v * 2 * K)
        assert (L * L).sum() == k2
        # Dropping the three small coefficients leaves rank at most two.
        mass += 3
        if j == 3:
            assert np.array_equal(L @ L.T, np.diag([K * K, K * K, 1, 1, 1, 0, 0, 0]))
    assert F(mass, k2) < F(1, 65536)
    if k >= 512:
        assert F(k - 1, k2) > F(1, 65536)
        print("stationary tail", k, "local upper", mass, "full lower", k - 1, "of", k2)
        return
    src = chain(entries, n)
    state, out, stats = convert(src, old, target, F(1, 4096))
    assert out == target
    assert stats["cuts"] == k * (k - 1) // 2 + 6
    assert stats["lost"] >= 0
    print(
        "stationary suffix",
        n,
        "cuts",
        stats["cuts"],
        "full",
        (k - 1) * (n - 1),
        "height",
        height(state),
    )


if __name__ == "__main__":
    for d, r, s in [(2, 2, 3), (2, 2, 4), (3, 3, 5), (5, 2, 7)]:
        exact(d, r, s)
    for K in (4, 64, 4096):
        small(K, 2, 5)
    audit_schedules(7)

    check_order(3, F(1, 4096), 64)
    check_order(3, F(1, 32), 64)
    check_order(63, F(1, 32), 64, False)

    quiet_suffix(8, 2048)
    quiet_suffix(512, 2048)
