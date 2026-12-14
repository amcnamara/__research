"""Test isolated, ambiguous and empty marker queries and read the actual changed clauses."""

from collections import Counter
from itertools import product

import numpy as np
from check_both_alignments_on_dense_signed_placements import extend
from check_common_zeros_against_four_numbered_demand_rows import paper
from joint_cover_on_reindexed_demand_checks import basis
from one_common_pair_of_checks_for_all_affine_marker_queries import (
    AffinePrint,
    affine_output,
    outer,
)
from relative_indexing_of_numbered_common_zero_kernels import align


def coset(q, rows, rhs, n):
    # Kernel of the augmented matrix cut at final entry one.
    aug = [a + (-b,) for a, b in zip(rows, rhs, strict=True)]
    sol = basis(q, aug, n + 1)
    point = next(x for x in sol if x[-1])
    start = tuple(t * pow(point[-1], -1, q) % q for t in point[:-1])
    dirs = [
        tuple((a - x[-1] * b) % q for a, b in zip(x[:-1], start, strict=True))
        for x in sol
        if x != point
    ]
    for z in product(range(q), repeat=len(dirs)):
        w = list(start)
        for k, v in zip(z, dirs, strict=True):
            if k:
                w = [(a + k * b) % q for a, b in zip(w, v, strict=True)]
        yield w


def simultaneous(system, i, beta, *, fixed=()):
    lists = []
    for q in (3, 5):
        rows = system.left[q]
        rhs = system.right(q, i, beta, fixed=fixed)
        zeros = [
            sum(1 << j for j, a in enumerate(w) if not a) for w in coset(q, rows, rhs, system.size)
        ]
        assert len(zeros) == q**system.number
        lists.append(zeros)
    return sum(not (x & y) for x, y in product(*lists))


def forbid(x):
    return tuple((i + 1) * (-1 if a else 1) for i, a in enumerate(x))


def small():
    inputs = tuple(product(range(2), repeat=3))
    tally = Counter()
    for mask in range(256):
        f = [forbid(x) for j, x in enumerate(inputs) if mask >> j & 1]
        sol = [x for j, x in enumerate(inputs) if not mask >> j & 1]
        s = outer(3, f)
        for i in range(3):
            counts = tuple(simultaneous(s, i, b) for b in (0, 1))
            assert counts == tuple(sum(x[i] == b for x in sol) for b in (0, 1))
            tally[tuple(b for b in (0, 1) if counts[b])] += 1
    assert tally == {(): 3, (0,): 45, (1,): 45, (0, 1): 675}
    print("Affine query signs", tally, flush=True)
    # Units, binary clauses, repeated variables and opposite occurrences.
    for f in ([(1,)], [(1, -2)], [(2, 2, -2)], [(1,), (-1,)], [(1, 1, 2), (-1, -2)]):
        sol = [x for x in inputs if all(any(x[abs(j) - 1] == int(j > 0) for j in c) for c in f)]
        s = outer(3, f)
        for i, b in product(range(3), range(2)):
            assert simultaneous(s, i, b) == sum(x[i] == b for x in sol)


def image(packet, first):
    q, s, _ = packet
    _, template, private, names = paper(q, len(s))
    m = np.zeros(max(max(private), max(names)) + 1, dtype=np.int32)
    m[3] = 3
    m[names] = s
    m[private] = np.arange(first, first + len(private))
    return m[abs(template)] * np.sign(template)


def differences(p, z):
    """Compare the full packet stream. Equal packet maps have identical triples."""
    assert p.header == z.header and p.mask == z.mask and p.swaps == z.swaps and p.pools == z.pools
    assert p.start == z.start and p.last == z.last
    first, index = p.start, len(p.header)
    changed = {}
    for old, new in zip(p.packets, z.packets, strict=True):
        q, source, links = old
        assert (q, len(source), links) == (new[0], len(new[1]), new[2])
        _, template, private, _ = paper(q, len(source))
        if old != new:
            assert source[1:] == new[1][1:] and new[1][0] == -1
            before, after = image(old, first), image(new, first)
            for k in np.flatnonzero((before != after).any(axis=1)):
                assert np.count_nonzero(before[k] != after[k]) == 1
                assert len(set(abs(after[k]))) == 3
                changed[int(index + k + 1)] = (q, after[k])
        first += len(private)
        index += len(template)
    assert Counter(q for q, _ in changed.values()) == {3: 6, 5: 10}
    return changed


def project(p, s, i, b, *, fixed=()):
    log = {}
    a = align(
        p.numbered(b, log),
        partition=tuple(tuple((p.ids[j], int(p.mask[j] > 0)) for j in g) for g in p.pools),
    )
    for q in (3, 5):
        u = [r + (k,) for r, k in zip(a.checks[q], a.constants[q], strict=True)]
        v = [r + (-k,) for r, k in zip(s.left[q], s.right(q, i, b, fixed=fixed), strict=True)]
        for rows in (u, v, u + v):
            assert len(basis(q, rows, s.size + 1)) == s.number + 1
        assert len(u) == len(v) == s.size - s.number
        w = next(coset(q, a.checks[q], [-k for k in a.constants[q]], s.size))
        per_site = [(y - 1) % q for y in w]
        assert all(0 <= y <= 13 for y in per_site)
        p.controls(b, p.word(per_site), field_only=q)
    return log["modular clauses"]


def lift(p, s, f, x, i, b, *, fixed=()):
    w = affine_output(3, f, x, i, b, fixed=fixed)
    assert all(w) and all(s.valid(w, i, b, q, fixed=fixed) for q in (3, 5))
    bits = p.word([a - 1 for a in w])
    raw = {p.ids[j]: a ^ int(p.mask[j] < 0) for j, a in enumerate(bits)}
    result, total = extend(p, b, raw)
    assert (len(result) - 1, total) == (2977257, 39588550)
    return result


def literal():
    x = (0, 1, 0)
    f = [forbid(z) for z in product(range(2), repeat=3) if z != x]
    s = outer(3, f)
    assert (s.size, s.number) == (49, 3)
    p = AffinePrint(s, None)
    idle = [lift(p, s, f, x, None, b) for b in (0, 1)]
    assert tuple(np.flatnonzero(idle[0] != idle[1])) == (1, 2)
    all_changes = set()
    for i in range(3):
        z = AffinePrint(s, i)
        fresh = lift(z, s, f, x, i, x[i])
        changed = differences(p, z)
        assert all_changes.isdisjoint(changed)
        all_changes.update(changed)
        for b, old in enumerate(idle):
            cost = project(z, s, i, b)
            lost = [
                (k, q) for k, (q, row) in changed.items() if not (old[abs(row)] == (row > 0)).any()
            ]
            assert len(lost) == 1 and lost[0][1] == (3 if b == 0 else 5)
            print("Marked", i, b, cost, lost, int(np.count_nonzero(old != fresh)), flush=True)
    assert len(all_changes) == 48


if __name__ == "__main__":
    small()
    literal()
