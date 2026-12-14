"""Verify fixed-copy addresses against an independent sequential expansion."""

from collections import Counter

import numpy as np
from check_joint_queries_on_actual_normalized_demand_rows import (
    D,
    d,
    draw,
    m,
    outer,
    pack,
    pads,
)
from crossed_charge_graphs_with_separate_token_pools import shift_name
from normalized_demand_rows_with_one_private_multiplier import inverse
from one_common_pair_of_checks_for_all_affine_marker_queries import Queries
from one_demand_block_per_numbered_clause import Expanded, Numbered, positives, template
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support


def census():
    for q in (3, 5):
        for count in range(1 + q, 41 + q):
            t = template(q, count)
            assert len(t.raw) == {3: 4800 + 10 * count, 5: 27200 + 34 * count}[q]
            assert len(t.local) == {3: 900 + 3 * count, 5: 2400 + 8 * count}[q]
        for length in range(q - 1, q + 1):
            seq = [positives(q, c, length) for c in range(q)]
            assert sorted(seq) == list(range(q))
            for c, p in enumerate(seq):
                for v in range(60, 74):
                    assert (p * (v + 1) + (length - p) * (134 - v) - c * (v - 59)) % q == 0
            print("copies", q, length, seq, flush=True)
        # The interior template is larger than a last packet.
        template(q, 40 + 2 * q)


def stream(p):
    yield from p.header
    for _, _, raw, names, _, start in p.modules():
        for row in raw:
            yield tuple(shift_name(names, x) for x in row)
    truth = p.controls(1, p.word([5]))
    for pool, side in zip(p.pools, p.swaps, strict=True):
        yield from p.banks(pool, side, start, truth)
        start += 120 * 264


def small(short):
    mode = "balanced" if short else "single"
    # Include the activation header in the shortened example.
    x = int(short)

    def host(c):
        return Support(
            Queries({3: ((c,), (0,)), 5: ((1,), (0,))}, {3: (0, x), 5: (0, 0)}, 1, 1), ((),) * x
        )

    hosts = [host(c) for c in (1, 2, 0)]
    fs = [Expanded(h, x, 0, short=short, mode=mode) for h in hosts]
    a = Numbered(1, 1, x, hosts[0].blank.neutral, x, 0, short=short, mode=mode)
    sizes = (a.names, a.count, 2 * a.names + 7 * a.count)
    assert all(f.sizes() == sizes for f in fs)
    print("layout", short, sizes, a.rows, a.banks, len(fs[0].packets), flush=True)
    calls = Counter()
    rows = []

    def read(q, i, j):
        assert not rows
        rows.append((q, i, j))
        calls[q, i, j] += 1
        return hosts[0].blank.left[q][i][j]

    diff = [0, 0]
    for k, (first, second, zero) in enumerate(zip(*(stream(f) for f in fs), strict=True)):
        rows.clear()
        assert a.clause(k, read) == first
        assert len(set(map(abs, first))) == 3
        assert tuple(map(abs, first)) == tuple(map(abs, second)) == tuple(map(abs, zero))
        for u, other in enumerate((second, zero)):
            if other != first:
                diff[u] += 1
                assert rows == [(3, 0, 0)]
                assert a.clause(k, lambda q, i, j, u=u: hosts[u + 1].blank.left[q][i][j]) == other
    assert k + 1 == a.count
    assert calls == {(q, i, 0): 2 * q * 135 * (q - int(short)) for q in (3, 5) for i in range(2)}
    p = [positives(3, c, 3 - short) for c in (1, 2, 0)]
    assert diff == [810 * abs(v - p[0]) for v in p[1:]]
    print("changes", diff, dict(calls), flush=True)
    for h, f in zip(hosts, fs, strict=True):

        def oracle(k, h=h):
            return a.clause(k, lambda prime, row, col: h.blank.left[prime][row][col])

        for q in (3, 5):
            for i in range(2):
                assert a.coefficient(q, i, 0, oracle) == h.blank.left[q][i][0]
        for mark in (0, 1):
            valid = [
                w for w in range(1, 15) if all(h.input(x).valid([w], 0, mark, q) for q in (3, 5))
            ]
            c = h.blank.left[3][0][0]
            assert valid == (
                [6] if mark and c else [1, 6, 11] if mark else {1: [5], 2: [10], 0: []}[c]
            )
            if short:
                assert not any(
                    all(h.input(0).valid([w], 0, mark, q) for q in (3, 5)) for w in range(1, 15)
                )
            if valid:
                w = valid[-1] if not c else valid[0]
                assert f.score(mark, f.word([w - 1])) == sizes
            print("signed", short, c, mark, valid, flush=True)


def recover(a, rows, oracle):
    """Only public blocks, no private multipliers, as input."""
    T = rows.upper
    u = T.size
    anchor = pads(3)[0]
    slots = [m * anchor + i for i in range(u)]
    assert T.lifts == tuple(tuple(int(i == j) for j in range(m)) for i in range(u))
    out = {}
    for i, j in rows.private.items():
        observed = np.array([a.coefficient(3, j, col, oracle) for col in slots])
        v = rows.residuals[i, 0, slots]
        M = np.stack([rows.block(i, T.vector(3**k))[0, slots] - v for k in range(u)], axis=1)
        sol = inverse(3, M) @ (observed - v) % 3
        out[i] = tuple(int(b) for b in sol)
    return out


def large():
    X = draw()
    checks = {}
    for q in (3, 5):
        A = pack(q, X[q][0])
        checks[q] = A.assemble(X[q][0])
    A = pack(3, X[3][0])
    known = {
        q: outer.blank.neutral[q] + (0,) * (len(checks[q]) - len(outer.blank.neutral[q]))
        for q in (3, 5)
    }
    changed = list(X[3][0])
    i = 102
    row = A.private[i]
    assert row == 1015
    changed[i] = A.upper.mul(changed[i], A.upper.vector(3))
    edit = A.assemble(changed)
    loc = np.argwhere(checks[3] != edit)
    assert set(loc[:, 0]) == set(range(row, row + 5))
    assert not np.any(checks[3][row : row + 5, : d * m]) and not np.any(
        edit[row : row + 5, : d * m]
    )
    for short in (True, False):
        a = Numbered(D * m, 3, 8, known, 255, 0, short=short)
        print(
            "scaled",
            short,
            a.names,
            a.count,
            a.rows,
            a.banks,
            [(g.packets, g.clauses, g.private, g.links) for g in a.shape.values()],
            flush=True,
        )
        used = []

        def oracle(k, used=used, a=a):
            used.append(k)
            return a.clause(k, lambda prime, idx, t: checks[prime][idx, t])

        result = recover(a, A, oracle)
        assert result == {i: X[3][0][i] for i in A.private}
        assert len(used) == 530 == len(set(used))
        print("read", len(used), len(result), min(used), max(used))
        for q in (3, 5):
            for j in (0, 2, 3, 10, 1014, 1015, 1019, 1020, 1279):
                for c in (0, 1, 549, 550, 554, D * m - 1):
                    assert a.coefficient(q, j, c, oracle) == checks[q][j, c]
        g = a.shape[3]
        changed_clauses = 0
        signs = 0
        for j, col in loc:
            for r in range(g.copies):
                k, slot, sign = a.probe(3, int(j), int(col), r)
                assert a.rows[3] + row * g.clauses <= k < a.rows[3] + (row + 5) * g.clauses
                one = oracle(k)
                two = a.clause(k, lambda q, x, y: edit[x, y])
                assert one[slot] * sign in (a.last, -a.last)
                assert tuple(map(abs, one)) == tuple(map(abs, two))
                if one != two:
                    assert one[slot] == -two[slot]
                    changed_clauses += 810
            signs += abs(
                positives(3, checks[3][j, col], g.copies) - positives(3, edit[j, col], g.copies)
            )
        assert changed_clauses == 810 * signs
        print("edit", len(loc), signs, changed_clauses, flush=True)


if __name__ == "__main__":
    census()
    large()
    small(False)
    small(True)
