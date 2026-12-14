"""Sparse views on a public anchor code, plus the full scaled row lift."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

import numpy as np
from check_joint_queries_on_actual_normalized_demand_rows import (
    D,
    K,
    coded,
    d,
    draw,
    m,
    outer,
    pack,
    pads,
    partial,
    rank,
)
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, units
from masking_private_demand_rows_with_public_anchor_checks import AnchorChecks, emit
from one_demand_block_per_numbered_clause import Numbered
from spurious_covers_from_certified_upper_multipliers import growth


def dim(A):
    return A.shape[1] - len(basis(3, A, A.shape[1])) if A.shape[1] else 0


def micro():
    T = Layer(3, 9, units(2), 2)
    anchors = (0, 1, 2, 3, 6)
    rand = Random(470)
    for rotating, assignment in enumerate([(1,) * 5, tuple(rand.randrange(1, 9) for _ in anchors)]):
        known = dict(zip(anchors, map(T.vector, assignment), strict=True))
        U = AnchorChecks.build(
            T, np.eye(2), {i: known[i] for i in anchors[:2]}, {i: known[i] for i in anchors[2:]}, 1
        )
        G = np.array(T.generate([known.get(i, T.vector(1)) for i in range(9)]))[:3, U.coordinates]
        words = np.array(list(product(range(3), repeat=3)))[1:] @ G % 3
        A = U.masks
        assert dim(A) == 7 and dim(G) == 3 and not np.any(G @ A.T % 3)
        v = words[np.count_nonzero(words, axis=1).argmin()]
        I = np.flatnonzero(v)
        assert list(I) == ([3, 5, 6, 8, 9] if rotating else [2, 4, 7, 9])
        census = Counter(dim(A[:, t]) for t in combinations(range(10), 4))
        assert census == ({4: 210} if rotating else {3: 1, 4: 209})
        for i in (4, 5):
            for a in range(1, 9):
                # Remove the two target digits entirely. The two residual
                # equations must still be independent modulo the seven masks.
                assert dim(np.vstack([A, U.at(i, T.vector(a))])) == 9
        assert (U.projections[4] @ v % 3).tolist() == [1, 1]
        print("F9", assignment, "minimum", len(I), v.tolist(), dict(census))
    return U, v


def projections(U, v):
    A = U.masks
    delta = [U.at(i, (1, 0))[1] for i in (4, 5)]
    # Compare uniform signs equal vs opposite. Detecting a sign in
    # one projection is equivalent to a jump in the local row rank.
    laws = []
    for h in delta:
        record = Counter()
        for k in range(11):
            for S in combinations(range(10), k):
                leaks = dim(np.vstack([A, h])[:, S]) != dim(A[:, S])
                record[k, leaks] += 1
        assert min(k for (k, leaks), count in record.items() if leaks and count) == 5
        laws.append(record)
    joint = Counter()
    for (k, left), a in laws[0].items():
        for (j, right), b in laws[1].items():
            joint[k + j, left and right] += a * b
    assert sum(joint.values()) == 2**20
    assert sum(joint[k, False] for k in range(10)) == 431910
    assert not sum(joint[k, True] for k in range(10)) and joint[10, True] > 0
    print("joint", joint[10, True], joint[10, False], sum(joint.values()))

    # A single repeated mask on both rows fails at one slot on each.
    assert [int(a[0]) for a in delta] == [1, 1]
    assert any(A[:, 0])
    hits = []
    for tau in (1, -1):
        hits.append(
            sum(((z + r) % 3 == 1) == ((z + tau * r) % 3 == 1) for r in (1, -1) for z in range(3))
        )
    assert hits == [6, 2]
    print("matched signs with reuse", hits)

    # Real clause sign addresses. Seven public checks, then two
    # two-digit residuals, with one public control row ahead of them.
    F = Numbered(18, 1, 0, {3: (0,) * 12, 5: (0,)}, 0, 0)
    views = np.array(list(product(range(3), repeat=7))) @ A % 3
    coords = np.flatnonzero(v)
    assert len(coords) == 5
    phases = []
    for i, residual in zip((4, 5), delta, strict=True):
        row = 9 + 2 * (i - 4)
        probe = []
        for j, col in enumerate(coords):
            rep = int(j == 4)
            k, u, z = F.probe(3, row, int(U.coordinates[col]), rep)
            probe.append((k, u, z * (-1) ** rep))

        pos = {int(x): j for j, x in enumerate(U.coordinates)}

        def step(data, probe=probe, row=row, pos=pos):
            def fetch(q, source, raw):
                assert (q, source) == (3, row)
                return int(data[pos[raw]])

            return tuple(z * F.clause(k, fetch)[u] // F.last for k, u, z in probe)

        pair = []
        for r in (1, -1):
            W = (views + r * residual) % 3
            signs = np.array([step(data) for data in W])
            assert np.array_equal(signs, 1 - 2 * (W[:, coords] == np.array([1, 1, 1, 1, 2])))
            amplitude = np.prod(signs, axis=1)
            pair.append(Fraction(int(amplitude.sum()), len(W)))
        assert pair == [Fraction(11, 81), Fraction(-7, 27)]
        phases.append(pair)
        print("five physical calls", row, [k for k, _, _ in probe], pair)
    (p, m1), (b, m2) = phases
    same = (2 + p * b + m1 * m2) / 4
    different = (2 + p * m2 + m1 * b) / 4
    assert same - different == Fraction(256, 6561)
    print("coherent plus", same, different, same - different)


def full():
    X = draw()
    mult = X[3][0]
    rows = pack(3, mult)
    old = rows.assemble(mult)
    P = pads(3)
    primary = {i: mult[i] for i in P[: K + 1]}
    extra = {i: mult[i] for i in P[K + 1 :]}
    assert list(extra) == [102]
    V = rows.residuals[P[0], :, P[0] * m : (P[0] + 1) * m]
    U = AnchorChecks.build(rows.upper, V, primary, extra, partial)
    rng = np.random.default_rng(1447)
    coins = rng.integers(0, 3, size=(260, 9))
    new, changed, fresh = emit(rows, U, mult, coins, first_top=d - 3)
    try:
        emit(rows, U, mult, coins, first_top=d - 4)
    except ValueError as error:
        assert "leading" in str(error)
    else:
        raise AssertionError("wrong start for the public leading checks")
    assert fresh == list(range(1015, 1020)) and len(changed) == 260
    assert np.array_equal(np.flatnonzero(np.any(new != old, axis=1)), changed)
    assert np.array_equal(new[:, : d * m], old[:, : d * m])
    # Reverse the additions using only the public rows with zero right side.
    public = [*range(d - 3, d - 3 + 5 - partial), *fresh]
    assert np.array_equal(new[np.ix_(public, U.coordinates)], U.masks)
    back = new.copy()
    back[changed] = (back[changed] - coins @ back[public]) % 3
    assert np.array_equal(back, old)
    G = coded(3, mult)
    assert rank(3, new) == 1280
    assert not np.any((new.astype(float) @ G.T.astype(float)) % 3)
    assert not np.any(new @ np.array(X[3][1]) % 3)
    assert not np.any(pack(5, X[5][0]).assemble(X[5][0]) @ np.array(X[5][1]) % 5)
    recovery = 0
    for i, row in rows.private.items():
        if i in extra:
            continue
        for j in range(5):
            diff = (new[row + j] - rows.residuals[i, j])[U.coordinates]
            assert U.recover(j, diff) == mult[i]
            recovery += 1
    # Recover from actual ternary signed probes on the first digit
    # at each private point. The digit RHS is known independently.
    rhs = {q: outer.blank.neutral[q] + (0,) * (1280 - 47) for q in (3, 5)}
    F = Numbered(D * m, 3, 8, rhs, 255, 0)
    reads = 0

    def oracle(k):
        nonlocal reads
        reads += 1
        return F.clause(k, lambda q, i, j: new[i, j] if q == 3 else None)

    for i, row in rows.private.items():
        if i in extra:
            continue
        w = [F.coefficient(3, row, int(j), oracle) for j in U.coordinates]
        assert U.recover(0, np.array(w) - rows.residuals[i, 0, U.coordinates]) == mult[i]
    assert recovery == 260 and reads == 52 * 2 * 53 * 11
    print(
        "scaled",
        len(fresh),
        len(changed),
        dim(U.masks),
        recovery,
        reads,
        "different",
        np.count_nonzero(new != old),
    )
    # The first d*m columns stayed fixed. Check both actual marker
    # residues over all original input masks on this same draw.
    crt = (10 * np.array(X[3][1]) + 6 * np.array(X[5][1])) % 15
    count = 0
    totals = []
    sums = new.reshape(1280, D, m).sum(axis=2)[:, :d]
    for mask in range(256):
        query = outer.input(mask)
        for j, b in product(range(3), range(2)):
            offset = outer.unamplified(mask, (b - 1,) * 3, j, b)
            w = crt.copy()
            w[: d * m] = (w[: d * m] + np.repeat(offset, m)) % 15
            assert np.all(w)
            assert np.array_equal((sums @ offset) % 3, query.right(3, j, b) + (0,) * (1280 - 47))
            count += 1
            if mask == 255 and j == 0:
                totals.append(int(np.sum(w + 59)))
    assert totals == [109596, 109739]
    print("unchanged offsets", count, totals)


def parameters():
    assert 65**32 < 2 * 64**32
    for n in (4, 5, 8, 12):
        x = growth(n)
        P = x.full + 1 + x.d
        hidden = x.D - x.d - P - 1
        cap = x.N // 2048
        t = x.full - x.d
        need = (466 * x.D + 999) // 1000
        assert 64 * P < x.D and 2048 * cap == x.N
        assert need <= min(hidden - 2 * x.full, 128 * x.d - 1 - x.full, 127 * x.d - P - x.full)
        ans = (t + 1) * (cap + 1) - 1
        print(
            n,
            "public anchors",
            P,
            "free",
            hidden,
            "cutoff",
            cap,
            "classical",
            ans,
            "coherent",
            ans // 2,
        )
        if n == 4:
            assert ans == 58740088


if __name__ == "__main__":
    parameters()
    projections(*micro())
    full()
