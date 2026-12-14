"""Check the exact depth of local propagation and a growing clause obstruction."""

from collections import Counter
from itertools import pairwise, product

import numpy as np
from failed_literals_for_selected_demand_sites import (
    assign,
    blocks,
    derive,
    extra,
    pins,
    unit,
)
from one_common_pair_of_checks_for_all_affine_marker_queries import AffinePrint, Queries
from one_pair_of_signed_demand_matrices_for_every_formula_size import Printed, Support
from one_physical_word_per_marked_demand_cover import additions, canonical
from physical_fibers_above_a_signed_demand_cover import Fiber, paper


def pairs(t):
    left = {
        q: tuple(
            tuple((1 if j % 2 == 0 else q - 1) if i == j // 2 else 0 for j in range(2 * t))
            for i in range(t)
        )
        for q in (3, 5)
    }
    return AffinePrint(Queries(left, {3: (0,) * t, 5: (0,) * t}, 0, 2 * t), None)


def full(p):
    n, added = additions(p)
    return n, np.concatenate([*blocks(p), added]).astype(np.int32)


def root_certificate(n, table, ins):
    """Exhaust all single assumptions by the residual incidence criterion."""
    z = np.zeros(n + 1, dtype=np.int8)
    assert assign(z, np.array(ins))
    status = z[abs(table)] * np.sign(table)
    residual = table[~(status == 1).any(axis=1)]
    free = z[abs(residual)] == 0
    sizes = free.sum(axis=1)
    assert sizes.min() == 2
    binary = residual[sizes == 2][free[sizes == 2]].reshape(-1, 2)
    triples = residual[sizes == 3]
    assert all((abs(table[:, i]) != abs(table[:, j])).all() for i, j in ((0, 1), (0, 2), (1, 2)))
    names, degrees = np.unique(abs(binary), return_counts=True)
    assert list(names[degrees > 1]) == [3] and not (binary == -3).any()

    # For (x OR y), -x can only force y, apart from the separately tested
    # assumption -3. A remaining triple cannot contain both x and -y.
    base = 2 * n + 1

    def key(a, b):
        return a.astype(np.int64) * base + b

    forbids = np.concatenate([key(x[x != 3], -y[x != 3]) for x, y in (binary.T, binary.T[::-1])])
    for i, j in ((0, 1), (0, 2), (1, 2)):
        left, right = triples[:, i], triples[:, j]
        assert not np.isin(key(left, right), forbids).any()
        assert not np.isin(key(right, left), forbids).any()
    t = z.copy()
    t[3] = -1
    assert unit(t, residual)
    assert np.count_nonzero(t[1:] == 0) == 58318
    t[4:6] = -1
    assert unit(t, table)
    assert np.count_nonzero(t[1:] == 0) == 2312
    return tuple(map(int, (len(binary), degrees.max(), len(triples))))


def depth():
    p = pairs(1)
    n, rows = full(p)
    assert len(rows) == 1340052
    for d in (1, 2, 4, 6):
        inputs = pins(p, 1, (1, d))
        assert root_certificate(n, rows, inputs) == (18089, 15961, 1303850)
        z = np.zeros(n + 1, dtype=np.int8)
        assert assign(z, np.array(inputs))
        assert unit(z, np.vstack((rows, extra(p))))
        assert np.count_nonzero(z[1:] == 0) == 90120
        report = Counter()
        w = derive(p, inputs, report)
        if d == 1:
            v, _ = canonical(p, 1, (1, d))
            assert np.array_equal(w, v)
        else:
            assert w is None and report["rejected"] == ((5, 13) if d == 4 else (3, 6))
        print("root", d, dict(report), flush=True)


def obligations(p, w):
    """Get candidate stopping sets with every outside value already known."""
    _, test = additions(p)
    assigned = 2 * w.astype(np.int8) - 1
    start = p.start
    off = 0
    entries = []
    stream = blocks(p)
    next(stream)
    for q, seq, links in p.packets:
        end = start + len(paper(q, len(seq))[2])
        t = off + 101 + (q - 1 if links else 0)
        entries.append((np.vstack((next(stream), test[off:t])), slice(start, end), links))
        off = t
        start = end
    out = [np.array([3, 4, 5])]
    for (a, x, l), (b, y, _) in pairwise(entries):
        if not l:
            continue
        z = assigned.copy()
        z[x] = 0
        z[y] = 0
        h = sum(int(w[e]) for e in l)
        k = min(max(0, h - 1), len(l) - 3)
        z[l[k : k + 2]] = 0
        assert unit(z, np.vstack((a, b)))
        S = np.flatnonzero(z[1:] == 0) + 1
        assert len(S) and np.all((z[1:] == 0) | (z[1:] == assigned[1:]))
        out.append(S)
    return out


def verify_stops(rows, w, ins, sets):
    # Independently inspect the whole real print, including every outside
    # occurrence and all header, token and selector clauses.
    owner = np.zeros_like(w, dtype=np.int64)
    for i, part in enumerate(sets, 1):
        assert np.all(owner[part] == 0)
        owner[part] = i
    assert np.all(owner[np.abs(ins)] == 0)
    cols = owner[abs(rows)]
    truth = w[abs(rows)] == (rows > 0)
    assert np.all(truth.any(axis=1))
    # A unit residual can arise only when exactly one name is in the
    # erased set and this name carries the clause's only true literal.
    unique = truth.sum(axis=1) == 1
    chosen = cols[unique][truth[unique]]
    assert np.all((chosen == 0) | ((cols[unique] == chosen[:, None]).sum(axis=1) >= 2))


def shortcuts(p):
    # On the independent-pair family a left weight already fixes all
    # intended link words. Print all fourteen implications, unconditionally.
    g = p.pools[0]
    rows = [(-p.mask[g[59]], p.mask[g[73]], -v) for v in (3, 4)]
    for d in range(1, 15):
        f = Fiber(p, 0, (d,) * len(p.pools))
        for j, g in enumerate(f.pools):
            left = p.pools[2 * (j // 2)]
            a, b = p.mask[left[g.T - 1]], p.mask[left[g.T]]
            for i, cuts in enumerate(g.legs):
                for e in cuts:
                    q = len(e.names)
                    h = (-e.base - e.sign * min(i, g.T)) % q
                    if h:
                        rows.append((-a, b, e.names[h - 1]))
                    if h < q - 1:
                        rows.append((-a, b, -e.names[h]))
    r = np.array(rows, dtype=np.int32)
    assert all((abs(r[:, i]) != abs(r[:, j])).all() for i, j in ((0, 1), (0, 2), (1, 2)))
    # Independent measure of the signed first- and second-visit prefixes.
    t = len(p.pools) // 2
    for q, expected in ((3, 101), (5, 118)):
        links = [e for prime, _, e in p.packets if prime == q and e]
        edge = {x for e in links for x in e}
        assert sum(abs(int(v)) in edge for v in r[:, 2]) == expected * t
        for d in range(1, 15):
            z = np.zeros(p.start, dtype=np.int8)
            assert assign(z, np.array(pins(p, 1, (d,) * (2 * t))))
            active = r[np.all(z[abs(r[:, :2])] != np.sign(r[:, :2]), axis=1), 2]
            stated = {int(x) for x in active if abs(int(x)) in edge}
            want = set()
            a = [1] * (59 + d) + [0] * (74 - d) + [1, 0]
            source = [int(q == 5)] * q + a + [1 - v for v in a]
            for i, e in enumerate(links):
                h = -sum(source[: 40 * (1 + i % 6)]) % q
                if h:
                    want.add(e[h - 1])
                if h < q - 1:
                    want.add(-e[h])
            assert stated == want
    return r


def linear(t):
    p = pairs(t)
    ds = (3, 3) * t
    n, rows = full(p)
    w, _ = canonical(p, 0, ds)
    ins = pins(p, 0, ds)
    sets = obligations(p, w)
    assert len(sets) == 12 * t + 1 and sum(map(len, sets)) == 1439 * t + 3
    verify_stops(rows, w, ins, sets)
    aux = shortcuts(p)
    assert len(aux) == 219 * t + 2
    print("disjoint", t, len(sets), list(map(len, sets[:13])), "added", len(aux), flush=True)
    for mark, digits in ((0, ds), (1, (14, 14) * t), (1, (1, 1) * (t - 1) + (4, 9))):
        z = np.zeros(n + 1, dtype=np.int8)
        assert assign(z, np.array(pins(p, mark, digits)))
        passed = unit(z, np.vstack((rows, aux)))
        assert passed == (digits[-1] == digits[-2])
        if passed:
            a, _ = canonical(p, mark, digits)
            assert np.array_equal(z[1:] > 0, a[1:]) and np.all(z[1:] != 0)


def small():
    for q in (0, 3, 5):
        left = {a: ((0,),) for a in (3, 5)}
        neutral = {a: (int(q == a),) for a in left}
        p = AffinePrint(Queries(left, neutral, 0, 1), None)
        rep = Counter()
        w = derive(p, pins(p, 0, (7,)), rep)
        assert rep["failed"] == 0 and rep["no inference"] == 0
        if q == 0:
            assert np.array_equal(w, canonical(p, 0, (7,))[0])
        else:
            assert w is None and rep["rejected"][0] == q
    p = pairs(1)
    summary = Counter()
    for d, b in product(range(1, 15), range(2)):
        rep = Counter()
        w = derive(p, pins(p, b, (d, d)), rep, shortcut=True)
        assert np.array_equal(w, canonical(p, b, (d, d))[0])
        assert rep["failed"] <= 24 and rep["no inference"] <= 12
        summary.update(rep)
    print("single packets and 28 paired words", dict(summary), flush=True)


def large():
    h = Support.small(3)
    for mode, m, x, q, old in (
        ("single", 251, (0, 1, 0), 0, ()),
        ("balanced", 223, (1, 0, 1), 2, (1, 0)),
    ):
        report = Counter()
        p = Printed(h, m, q, fixed=old, mode=mode)
        ds = h.unamplified(m, x, q, x[q], fixed=old)
        w = derive(p, pins(p, x[q], ds), report, shortcut=bool(x[q]))
        print(mode, m, dict(report), flush=True)
        assert np.array_equal(w, canonical(p, x[q], ds)[0])
        assert report["failed"] == 1352
        assert report["clauses"] == (40702154 if mode == "single" else 40702205)


if __name__ == "__main__":
    depth()
    linear(1)
    linear(2)
    small()
    large()
