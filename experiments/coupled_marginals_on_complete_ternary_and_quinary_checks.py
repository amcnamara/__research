"""Locally identical honest distributions on the two separately feasible affine arms.

The witness of local feasibility is not a joint assignment. All arithmetic in the
tests is exact. The 110 coordinates use the archived seed-1 projective fixture.
"""

from itertools import combinations, product
from random import Random

import numpy as np
from dense_checks_on_numbered_demand_intervals import columns, projective
from one_common_pair_of_checks_for_all_affine_marker_queries import Queries, dualize

# Rows u, columns v. Divide by 120 for a probability table.
JOINT = np.array([[0, 10, 10, 10, 10], [12, 7, 7, 7, 7], [12, 7, 7, 7, 7]], dtype=np.int64)
WINDOW = (0, 1, 38)


def joint_weights():
    """Columns of each conditional table are the 14 legal CRT lifts in order."""
    r = np.arange(1, 15)
    m = JOINT[r % 3, r % 5]
    assert np.all(m > 0) and m.sum() == 120
    laws = {}
    for q in (3, 5):
        a = (np.arange(q)[:, None] == (r % q)[None, :]) * m[None, :]
        assert np.all(a.sum(axis=1) == 120 // q) and np.array_equal(a.sum(axis=0), m)
        laws[q] = a
    return laws


def words(c, q, b=0):
    h = len(c[q][0])
    messages = np.array(tuple(product(range(q), repeat=h)), dtype=np.int16)
    return (messages @ np.asarray(c[q], dtype=np.int16).T + b) % q


def mask(w):
    return int.from_bytes(np.packbits(w == 0, bitorder="little").tobytes(), "little")


def obstruction(c):
    sets = {q: set(map(mask, words(c, q))) for q in (3, 5)}
    overlaps = [(x & y).bit_count() for x, y in product(*sets.values())]
    assert not any(mask(words(c, q, 1)[0]) for q in (3, 5))
    return min(overlaps), max(overlaps)


def triangles(q, c):
    """Enumerate all weight-three checks once up to scaling."""
    paired = {tuple(k * v % q for v in row): (i, k) for i, row in enumerate(c) for k in range(1, q)}
    for j in range(len(c)):
        for i in range(j):
            for h in range(1, q):
                s = tuple((a + h * b) % q for a, b in zip(c[i], c[j], strict=True))
                if s in paired and paired[s][0] > j:
                    k, x = paired[s]
                    yield i, j, k, 1, h, -x


def sparse(q, c):
    """A spanning subset grants a direct upper bound for arbitrary positive gluing."""
    rows = []
    pivots = {}
    count = 0
    for t in triangles(q, c):
        count += 1
        r = np.zeros(len(c), dtype=np.int16)
        r[list(t[:3])] = t[3:]
        w = r.copy()
        for p, v in pivots.items():
            if w[p]:
                w = (w - int(w[p]) * v) % q
        if w.any():
            pivot = int(w.nonzero()[0][0])
            pivots[pivot] = (w * pow(int(w[pivot]), -1, q)) % q
            rows.append(tuple(int(a % q) for a in r))
    assert len(rows) == len(c) - len(c[0])
    assert not (np.asarray(rows) @ np.asarray(c) % q).any()
    return count, rows


def fixture():
    c = columns()
    left = {}
    rhs = {}
    for q in (3, 5):
        count, rows = sparse(q, c[q])
        assert count == {3: 3627, 5: 5586}[q]
        left[q] = dualize(q, rows, [range(110)])
        assert tuple(sum(r) % q for r in left[q]) == (1,) + (0,) * (len(rows) - 1)
        rhs[q] = ((-5) % q,) + (0,) * (len(rows) - 1)
        print(q, "triples", count, "rank", len(rows), flush=True)
    return Queries(left, rhs, 1, 110)


def pair_laws(c):
    laws = joint_weights()
    # Integer sums over full cosets. Each pair of groups includes whole 133-site
    # choices plus every token bit via the same independent lifting kernel.
    for q in (3, 5):
        v = words(c, q)
        assert np.array_equal(JOINT.sum(axis=1 if q == 3 else 0), np.full(q, 120 // q))
        for i, j in combinations(range(110), 2):
            hist = np.bincount(q * v[:, i] + v[:, j], minlength=q * q).reshape(q, q)
            assert np.all(hist == len(v) // q**2)
        # A translation only permutes each pair table. Condition on group 0
        # reading 1 at the marker, and query any remaining group.
        for b in (0, 1):
            row = (v + b) % q
            a = row[row[:, 0] == 1]
            for j in range(1, 110):
                raw = np.bincount(a[:, j], minlength=q)
                assert np.array_equal(q * raw @ laws[q], len(a) * laws[q].sum(axis=0))
            print(q, b, "pinned", len(a), "each", len(a) // q, flush=True)


def physical_test(c):
    """Compare one physical contact in each group, with no whole-count query."""
    # Half the time the designated first T names are positive. Half the time
    # a uniform T-subset is positive. Factor 266 clears both denominators.
    occupancy = 59 + np.arange(1, 15)
    site = 133 * (occupancy[None, :] >= np.arange(60, 75)[:, None]) + occupancy[None, :]
    assert np.array_equal(site[:-1] - site[1:], 133 * np.eye(14, dtype=int))
    laws = joint_weights()
    for b in (0, 1):
        seen = {}
        for q in (3, 5):
            w = words(c, q, b)[:, WINDOW]
            hist = np.bincount(w[:, 0] * q**2 + w[:, 1] * q + w[:, 2], minlength=q**3).reshape(
                (q,) * 3
            )
            assert np.count_nonzero(hist) == (9 if q == 3 else 125)
            assert np.all(hist[hist > 0] == hist.max())
            # Multiply the local channels by q so each denominator is 120*266.
            channel = q * laws[q] @ site.T
            # Normalize the histogram first. Multiply by 1125=9*125.
            assert len(w) % (9 if q == 3 else 125) == 0
            hist = hist // hist.max() * (125 if q == 3 else 9)
            weights = np.einsum("abc,ai,bj,ck->ijk", hist, channel, channel, channel, optimize=True)
            assert int(weights.max()) <= 1125 * (120 * 266) ** 3 < 2**63
            seen[q] = weights
        diff = seen[3] - seen[5]
        assert diff.any()
        index = tuple(map(int, np.unravel_index(np.argmax(np.abs(diff)), diff.shape)))
        print(
            "Contact",
            b,
            tuple(i + 60 for i in index),
            int(diff[index]),
            1125 * (120 * 266) ** 3,
            "nonzero",
            np.count_nonzero(diff),
            flush=True,
        )


def interpolant(values, q, target, t):
    """Unnormalized reproduction of a prescribed point on all t-site marginals."""
    f = np.ones(len(values), dtype=np.int64)
    for k in range(1, t + 1):
        for subset in combinations(range(values.shape[1]), k):
            j = list(subset)
            f += np.prod(q * (values[:, j] == target[j]) - 1, axis=1)
    return f


def signed(c):
    # Anchor each side at its all-zero field word with opposite residues all one.
    # Interpolate the needed singleton distribution on the other arm, where the
    # target need not itself occur. CRT representatives are 6 and 10 respectively.
    v = {q: words(c, q) for q in (3, 5)}
    a, b = len(v[3]), len(v[5])
    x = pow(a, -1, b)
    y = (1 - x * a) // b
    assert x * a + y * b == 1
    common = np.zeros(15, dtype=np.int64)
    common[6] = y * b
    common[10] = x * a
    for q, n, m, k, anchor in ((3, a, x, y * b, 6), (5, b, y, x * a, 10)):
        w = v[q]
        z = interpolant(w, q, np.ones(110, dtype=int), 1)
        assert z.min() < 0 and int(z.sum()) == n
        # A non-target symbol deterministically uses an opposite one.
        other = (w != 1).astype(np.int16)
        full = (10 * w + 6 * other if q == 3 else 6 * w + 10 * other) % 15
        assert full.min() > 0 and np.array_equal(full % q, w)
        for j in range(110):
            mass = np.zeros(15, dtype=np.int64)
            np.add.at(mass, full[:, j], m * z)
            mass[anchor] += k
            assert np.array_equal(mass, common)
        print(
            "Signed",
            q,
            n,
            m,
            "range",
            int(z.min()),
            int(z.max()),
            "common",
            common[[6, 10]],
            flush=True,
        )
    # A one-coordinate pin leaves a forced bijection on the other two coordinates.
    # The all-one singleton target violates it, even over signed integer weights.
    t = v[3][:, WINDOW]
    assert not ((t @ np.array([1, 2, -1])) % 3).any()
    a = t[t[:, 0] == 1]
    assert np.array_equal(a[:, 1] == 1, a[:, 2] == 0)
    lost = interpolant(a[:, 1:], 3, np.array([1, 1]), 1)
    assert lost[a[:, 1] == 1].sum() != len(a) or lost[a[:, 2] == 1].sum() != len(a)
    print(
        "Failed pinned point", len(a), int(lost[a[:, 1] == 1].sum()), int(lost[a[:, 2] == 1].sum())
    )
    # A separate two-site interpolation control with strength four.
    for q in (3, 5):
        v0 = np.array(tuple(product(range(q), repeat=4)))
        mat = np.column_stack((v0, (-v0.sum(axis=1)) % q))
        target = np.array([1, 0, 0, 0, 0])
        mass = interpolant(mat, q, target, 2)
        for i, j in combinations(range(5), 2):
            h = np.zeros((q, q), dtype=int)
            np.add.at(h, (mat[:, i], mat[:, j]), mass)
            assert np.count_nonzero(h) == 1 and h[target[i], target[j]] == len(mat)


if __name__ == "__main__":
    c = columns()
    wide = {3: projective(3, 6), 5: Random(13).sample(projective(5, 5), 364)}
    assert obstruction(wide)[0] == 8
    assert obstruction(c)[0] == 1
    print("Common zero ranges", obstruction(c), obstruction(wide))
    fixture()
    pair_laws(c)
    physical_test(c)
    signed(c)
