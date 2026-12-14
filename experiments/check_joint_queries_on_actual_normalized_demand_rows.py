"""Read complete ordered rows, replay the fixed affine verifier, and test packet movement."""

from dataclasses import replace

import numpy as np
from coupled_demand_multipliers_with_correct_prime_laws import quotient
from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, dot, units
from normalized_demand_rows_with_one_private_multiplier import normalize
from one_common_pair_of_checks_for_all_affine_marker_queries import (
    AffinePrint,
    affine_output,
    dualize,
)
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support
from spurious_covers_from_certified_upper_multipliers import growth

D, m, d = 156, 11, 50
K, partial = 51, 1
outer = Support.small(3)
U = units(m)


def layers(q):
    sites = range(q == 5, 5 + (q == 5))
    base = U[10:]
    minor = [x for x in range(10) if x not in sites]
    lower = [U[i] for i in minor]
    lower[0] = tuple(x + y for x, y in zip(lower[0], U[2], strict=True))
    return base, Layer(q, D, tuple(lower), 4), Layer(q, D, tuple(U[i] for i in sites), K + 1)


def pads(q):
    return tuple(range(50, 103)) if q == 3 else tuple(range(103, 156))


def pack(q, mult):
    z = pads(q)
    scalar = pads(8 - q)[0]
    known = {i: mult[i] for i in (*range(d), *z[: K + 1], scalar)}
    return normalize(outer, *layers(q), K, partial, z, z[: K + 1], scalar, known)


def frame(anchor, edit):
    q = 3
    m = 7
    D = 9
    N = D * m
    S = units(m)
    L = S[4:5]
    M = S[5:]
    H = S[:4]
    u = Layer(q, D, M, 3)
    v = Layer(q, D, H, 3)
    gen = [(0,) * (i * m) + L[0] + (0,) * ((D - 1 - i) * m) for i in range(D)]
    gen += u.generate([u.vector(1)] * D)
    gen += v.generate([v.vector(edit if k == 2 else 1) for k in range(D)])[:9]
    gen += [
        tuple(int(i >= 6) for i in range(D) for _ in range(m)),
        tuple(int(i < 2) for i in range(D) for _ in range(m)),
    ]
    inds = [
        m * i + j for i in ([0, 1, 3, 4, 5, 6, 2, 7, 8] if anchor else range(D)) for j in range(m)
    ]
    A = basis(q, [tuple(r[j] for j in inds) for r in gen], N)
    A = tuple(tuple(r[inds.index(j)] for j in range(N)) for r in A)
    C = dualize(q, A, [range(m, 2 * m)])
    assert len(C) == 37 and all(not dot(h, g) % q for h in C for g in gen)
    assert all(sum(h[m : 2 * m]) % q == int(j == 0) for j, h in enumerate(C))
    rhs = [sum(h[:m]) % q for h in C]
    return C, rhs


def pivot_control():
    for anc in [False, True]:
        A, R = frame(anc, 1)
        touched = set()
        for u in range(2, 81):
            B, S = frame(anc, u)
            touched |= {i for i, (a, b) in enumerate(zip(A, B, strict=True)) if a != b}
            assert R == S
        if anc:
            assert touched == {19, 20, 21, 22}
        else:
            assert len(touched) == 34 and 0 in touched
        print("pilot", anc, len(touched), "of", len(A), "changed")


def finite_transport():
    # Only the actual scaled dimensions. The signed transport proof
    # provides a general polynomial algorithm by max flow.
    a, b = (
        np.asarray([layers(q)[2].vector(i) for i in range(1, q**5)], dtype=np.int64) for q in (3, 5)
    )
    n, h = len(a), len(b)
    ok = np.ones((n, h), dtype=bool)
    for i, j, u, v in ((1, 0, 0, 0), (2, 1, 2, 4), (3, 2, 0, 0), (4, 3, 0, 0)):
        ok &= ~((a[:, i, None] == u) & (b[None, :, j] == v))
    flow = np.zeros((n, h), dtype=int)
    due = np.full(h, n, dtype=int)
    for i in sorted(range(n), key=lambda k: int(ok[k].sum())):
        left = h
        for j in np.flatnonzero(ok[i] & (due > 0)):
            r = min(left, due[j])
            flow[i, j] += r
            due[j] -= r
            left -= r
            if left == 0:
                break
        while left > 0:
            j = int(np.flatnonzero(due)[0])
            k, l = np.argwhere((flow > 0) & ok[i, None, :] & ok[:, j, None])[0]
            r = min(left, due[j], flow[k, l])
            flow[k, l] -= r
            flow[i, l] += r
            flow[k, j] += r
            due[j] -= r
            left -= r
    assert np.all(flow >= 0) and np.all(flow.sum(axis=0) == n) and np.all(flow.sum(axis=1) == h)
    assert not flow[~ok].any()
    return [
        (tuple(map(int, a[i])), tuple(map(int, b[j])), int(flow[i, j]))
        for i, j in np.argwhere(flow)
    ]


def draw():
    T = finite_transport()
    assert sum(w for _, _, w in T) == (3**5 - 1) * (5**5 - 1)
    pad = pads(3)[: K + 1] + pads(5)[:1]
    t = layers(3)[2]
    vanish = []
    for i in range(D):
        v = t.vector(1)
        for j in range(d):
            v = t.mul(v, tuple((a - b) % 3 for a, b in zip(t.vector(i), t.vector(j), strict=True)))
        vanish.append(v)

    def eval_poly(a):
        return tuple(
            tuple((x + y) % 3 for x, y in zip(t.vector(1), t.mul(a, v), strict=True))
            for v in vanish
        )

    chosen = next(k for k in range(1, 3**5) if all(map(any, eval_poly(t.vector(k)))))
    e3 = eval_poly(t.vector(chosen))
    print("positive transport entries", len(T), "correction", chosen, flush=True)
    result = {}
    for q in (3, 5):
        high = layers(q)[2]
        z = tuple(int(2 != j) for j in range(q == 5, 5 + (q == 5)))
        y = tuple(int(j not in range(q == 5, 5 + (q == 5)) or j == 2) for j in range(m))
        mult = []
        word = []
        for i in range(D):
            f = e3[i] if q == 3 else high.vector(1)
            if i < d or i in pad:
                a = z
            else:
                h = T[(113 * i + 21) % len(T)][q == 5]
                a = quotient(high, h, f)
            mult.append(a)
            scaled = high.lift(high.mul(a, f))
            word.extend((x + v) % q for x, v in zip(y, scaled, strict=True))
        assert all(a == 1 for a in word[: d * m])
        result[q] = tuple(mult), tuple(word)
    assert all(x or y for x, y in zip(result[3][1], result[5][1], strict=True))
    return result


def coded(q, mult):
    base, low, high = layers(q)
    G = []
    for i in range(D):
        for v in base:
            G.append((0,) * (i * m) + v + (0,) * ((D - i - 1) * m))
    G += low.generate([low.vector(1)] * D)
    G += high.generate(mult)[: high.size * K + partial]
    G.append(tuple(int(i in pads(8 - q)) for i in range(D) for j in range(m)))
    zero = affine_output(3, outer.clauses, (0, 0, 0))
    for k in range(3):
        vals = affine_output(3, outer.clauses, units(3)[k])
        G.append(
            tuple((a - b) % q for a, b in zip(vals, zero, strict=True) for j in range(m))
            + (0,) * ((D - d) * m)
        )
    return np.array(G, dtype=np.int32)


def rank(q, A):
    # Independent sparse pivot elimination in the original order.
    X = A.astype(np.int16, copy=True)
    live = np.ones(len(X), dtype=bool)
    for col in range(X.shape[1]):
        nz = np.flatnonzero(live & (X[:, col] != 0))
        if len(nz) == 0:
            continue
        pivot = nz[0]
        live[pivot] = False
        if len(nz) == 1:
            continue
        row = (X[pivot, col:] * pow(int(X[pivot, col]), -1, q)) % q
        js = nz[1:]
        X[js, col:] = (X[js, col:] - X[js, col, None] * row) % q
    return int((~live).sum())


def compare():
    X = draw()
    checks = {}
    crt = (10 * np.array(X[3][1]) + 6 * np.array(X[5][1])) % 15
    assert np.all(crt)
    for q in (3, 5):
        mult, w = X[q]
        # The quinary data are all public to the row algorithm.
        A = pack(q, mult)
        B = A.assemble(mult)
        G = coded(q, mult)
        assert np.all((B @ np.asarray(w)) % q == 0)
        assert B.shape == (1280, 1716) and G.shape == (436, 1716)
        assert rank(q, B) == 1280 and rank(q, G) == 436
        # All products and sums here are exact integers below 2^53.
        assert np.all((B.astype(np.float64) @ G.T.astype(np.float64)) % q == 0)
        print(q, "weight", np.min(np.sum(B != 0, axis=1)), "zeros", w.count(0), flush=True)
        edits = []

        def packets(S, q=q):
            M = (S + q // 2) % q - q // 2
            return (q + 135 * np.abs(M).sum(axis=1) + 39) // 40

        for i, row in A.private.items():
            for j in range(5):
                assert A.recover(i, j, B[row + j]) == mult[i]
            # A nonconstant field factor changes every row on that site.
            b = A.upper.mul(mult[i], A.upper.vector(q))
            C = A.block(i, b)
            assert np.all(np.any(C != B[row : row + 5], axis=1))
            u, v = packets(B[row : row + 5]), packets(C)
            if sum(u) != sum(v):
                edits.append((i, row, int(sum(u)), int(sum(v))))
        print(
            "recoveries",
            5 * len(A.private),
            "length-changing blocks",
            len(edits),
            edits[:2],
            flush=True,
        )
        i, row, *_ = edits[0]
        assert (len(edits), edits[0]) == {
            3: (53, (102, 1015, 3665, 3678)),
            5: (52, (51, 1015, 6301, 6358)),
        }[q]
        changed = list(mult)
        changed[i] = A.upper.mul(mult[i], A.upper.vector(q))
        fresh = pack(q, changed)
        C = fresh.assemble(changed)
        assert np.flatnonzero(np.any(B != C, axis=1)).tolist() == list(range(row, row + 5))
        # Run the original emitter on exactly the five rows. This
        # checks lengths, not absolute addresses of these sliced packets.
        for Atest, total in zip((B, C), edits[0][2:], strict=True):
            sl = replace(
                outer.blank,
                size=D * m,
                left={q: Atest[row : row + 5].tolist(), 8 - q: []},
                neutral={q: (0,) * 5, 8 - q: ()},
            )
            raw = AffinePrint(sl, None)
            assert len(raw.packets) == total
        checks[q] = B
    host = Support.from_checks(3, {q: B.tolist() for q, B in checks.items()}, repeat=m)
    for q in (3, 5):
        assert np.array_equal(host.blank.left[q], checks[q])
        assert host.blank.neutral[q] == outer.blank.neutral[q] + (0,) * (1280 - 47)
    for mark in (0, 1):
        raw = outer.unamplified(255, (mark - 1,) * 3, 0, mark)
        w = crt.copy()
        w[: d * m] = (w[: d * m] + np.repeat(raw, m)) % 15
        assert np.all(w) and all(host.input(255).valid(w.tolist(), 0, mark, q) for q in (3, 5))
        assert np.sum(w + 59) == (109596, 109739)[mark]
        print("mark", mark, "positive terms", int(np.sum(w + 59)), flush=True)
    # Test all old signed masks at all first queries against the same
    # calibrated right sides, using the repeated-column sums.
    sums = {q: checks[q].reshape(1280, D, m).sum(axis=2)[:, :d] for q in (3, 5)}
    checked = 0
    for mask in range(256):
        sys = host.input(mask)
        for j in range(3):
            for mark in (0, 1):
                offset = np.asarray(outer.unamplified(mask, (mark - 1,) * 3, j, mark))
                assert np.all((offset + 1) % 15)
                for q in (3, 5):
                    # The two new words were tested above in the kernels.
                    assert np.array_equal((sums[q] @ offset) % q, sys.right(q, j, mark))
                checked += 1
    print("paired offsets", checked, flush=True)
    return checks, host


def size_test():
    for n in (4, 5, 8, 12):
        x = growth(n)
        common = x.D - x.d - x.full - 2
        fresh = x.full - x.d
        limit = (466 * x.D + 999) // 1000
        assert limit <= min(
            common - 2 * x.full, 128 * x.d - 1 - x.full, 127 * x.d - x.full - 1 - x.full
        )
        assert 2 * x.full * (99 * x.m // 100) * 2 * 100 < 4 * x.N
        print(
            "names",
            n,
            "public positions",
            x.D - common,
            "hidden",
            common,
            "unseen through",
            fresh,
            "paired test budget",
            limit,
        )


if __name__ == "__main__":
    size_test()
    pivot_control()
    compare()
