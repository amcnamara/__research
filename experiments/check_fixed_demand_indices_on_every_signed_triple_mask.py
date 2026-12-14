"""Exact base controls for the fixed high-support specialization theorem."""

from collections import Counter
from itertools import combinations, product

import numpy as np
from check_affine_marker_queries_on_signed_demand_rows import (
    extend,
    forbid,
    image,
    paper,
    project,
    simultaneous,
)
from joint_cover_on_reindexed_demand_checks import basis
from one_common_pair_of_checks_for_all_affine_marker_queries import affine_output
from one_pair_of_signed_demand_matrices_for_every_formula_size import (
    Printed,
    Support,
    pin,
)


def truth(host):
    words = tuple(product(range(2), repeat=3))
    assert host.clauses == tuple(forbid(x) for x in words)
    cases = Counter()
    partial = Counter()
    for mask in range(256):
        s = host.input(mask)
        sol = [x for j, x in enumerate(words) if not mask >> j & 1]
        assert s.left is host.blank.left and s.neutral[5] is host.blank.neutral[5]
        assert tuple(
            (y - z) % 3 for y, z in zip(host.blank.neutral[3], s.neutral[3], strict=True)
        ) == tuple((mask >> (j - 3)) & 1 if 3 <= j < 11 else 0 for j in range(47))
        for i in range(3):
            for r in range(2**i):
                fixed = tuple((r >> j) & 1 for j in range(i))
                pair = tuple(simultaneous(s, i, b, fixed=fixed) for b in (0, 1))
                assert pair == tuple(sum(x[: i + 1] == fixed + (b,) for x in sol) for b in (0, 1))
                partial[sum(bool(z) for z in pair)] += 1
            pair = tuple(simultaneous(s, i, b) for b in (0, 1))
            assert pair == tuple(sum(x[i] == b for x in sol) for b in (0, 1))
            cases[tuple(map(bool, pair))] += 1
    assert cases == {(False, False): 3, (True, False): 45, (False, True): 45, (True, True): 675}
    assert partial == {2: 769, 1: 734, 0: 289}
    print("Same matrices, all inputs", cases, partial, flush=True)


def repeated(host):
    # A small structural test, without any distance claim. Threefold repetition
    # and two pad slots. Scramble both dual bases before recovering the directions.
    repeat = 3
    linear = []
    zero = affine_output(3, host.clauses, (0,) * 3)
    for x in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        v = affine_output(3, host.clauses, x)
        linear.append(
            tuple(a - b for a, b in zip(v, zero, strict=True) for _ in range(repeat)) + (0, 0)
        )
    N = len(linear[0])
    checks = {}
    for q in (3, 5):
        rows = list(basis(q, linear, N))[::-1]
        for i in range(1, len(rows)):
            rows[i] = tuple((r + s) % q for r, s in zip(rows[i], rows[i - 1], strict=True))
        checks[q] = rows
    obj = Support.from_checks(3, checks, repeat=repeat)
    for mask in range(256):
        s = obj.input(mask)
        for x in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]:
            w = host.unamplified(mask, x, 2, x[2], fixed=x[:2])
            assert all(
                s.valid([a for a in w for _ in range(repeat)] + [0, 0], 2, x[2], q, fixed=x[:2])
                for q in (3, 5)
            )
    # A check matrix dropping one whole activation direction is refused.
    escaped = linear + [tuple(int(39 * repeat <= j < 40 * repeat) for j in range(N))]
    try:
        Support.from_checks(3, {**checks, 3: basis(3, escaped, N)}, repeat=repeat)
    except ValueError as e:
        assert "dependent spare" in str(e)
    else:
        raise AssertionError("dependent activation accepted")
    print("Repeated directions", N, 4 * 256, "and one omitted direction rejected", flush=True)


def tally(rows, r):
    return Counter(tuple(sorted(t)) for row in rows for t in combinations(row, r))


def pins():
    # Within a fixed scope of three names there are 8 possible proper signed
    # clauses. Test all subset pairs after cancellation of common rows.
    rows = list(product((3, -3), (4, -4), (6, -6)))
    seen = {}
    ties = []
    for mask in range(256):
        part = [r for i, r in enumerate(rows) if mask >> i & 1]
        pair = tuple(sorted(tally(part, 2).items()))
        if pair in seen:
            ties.append({frozenset(part), seen[pair]})
        seen[pair] = frozenset(part)
    assert ties == [{frozenset(pin(6, b, True)) for b in range(2)}]
    print("Signed pair census", len(seen), "classes, one collision")


def direct_changes(off, on):
    assert off.header == on.header and off.mask == on.mask and off.pools == on.pools
    first = off.start
    changes = {}
    cursor = len(off.header) + 1
    for x, y in zip(off.packets, on.packets, strict=True):
        q, seq, links = x
        _, template, private, _ = paper(q, len(seq))
        if x != y:
            assert q == y[0] == 3 and links == y[2] and seq[1:] == y[1][1:]
            before, after = image(x, first), image(y, first)
            assert np.array_equal(abs(before), abs(after))
            changed = np.flatnonzero((before != after).any(axis=1))
            assert len(changed) == 6 and np.count_nonzero(before != after) == 6
            for j in changed:
                changes[int(cursor + j)] = after[j]
        first += len(private)
        cursor += len(template)
    return changes


def pinned_changes(off, on, balanced):
    assert off.packets == on.packets and off.pools == on.pools and off.swaps == on.swaps
    assert off.mask == on.mask and off.start == on.start
    assert (off.gates, off.pin_rows) == (on.gates, on.pin_rows)
    u, v = np.array(off.header), np.array(on.header)
    assert np.array_equal(abs(u), abs(v))
    changed = np.flatnonzero((u != v).any(axis=1))
    assert set(changed) == {
        j for z in off.pins if off.pins[z] != on.pins[z] for j in on.pin_rows[z]
    }
    assert np.count_nonzero(u != v) == len(changed)
    assert all(len(set(map(abs, row))) == 3 for row in on.header)
    if balanced:
        for r in (1, 2):
            assert tally(off.header, r) == tally(on.header, r)
    return {int(j) + 1: v[j] for j in changed}


def lift(host, mask, x, i, fixed, mode):
    s = host.input(mask)
    mark = x[i]
    p = Printed(host, mask, i, fixed=fixed, mode=mode)
    w = host.unamplified(mask, x, i, mark, fixed=fixed)
    assert all(w)
    for b in (0, 1):
        assert project(p, s, i, b, fixed=fixed) == 13118000
    bits = p.word([a - 1 for a in w])
    raw = {p.ids[j]: a ^ int(p.mask[j] < 0) for j, a in enumerate(bits)}
    word, count = extend(p, mark, raw)
    assert len(word) - 1 == (3062637 if mode == "direct" else 3062660)
    assert count == {"single": 40615756, "balanced": 40615806, "direct": 40615714}[mode]
    return p, word


def prints(host):
    # Two opposite singleton solutions and the no-solution neighbor.
    for mode in ("single", "balanced", "direct"):
        cost = {"single": 1, "balanced": 4, "direct": 6}[mode]

        def diff(a, b, mode=mode):
            return (
                direct_changes(a, b)
                if mode == "direct"
                else pinned_changes(a, b, mode == "balanced")
            )

        off = Printed(host, 0, 0, mode=mode)
        edits = set()
        for j in range(8):
            row = diff(off, Printed(host, 1 << j, 0, mode=mode))
            assert len(row) == cost and edits.isdisjoint(row)
            edits.update(row)
        full = Printed(host, 255, 0, mode=mode)
        assert edits == set(diff(off, full))
        first = []
        for x in ((0, 1, 0), (1, 0, 1)):
            mask = 255 ^ (1 << (2 if x[0] == 0 else 5))
            p, word = lift(host, mask, x, 0, (), mode)
            change = diff(p, full)
            lost = [k for k, r in change.items() if not (word[abs(r)] == (r > 0)).any()]
            assert len(change) == cost and len(lost) == 1
            first.append(p)
            last, _ = lift(host, mask, x, 2, x[:2], mode)
            if mode != "direct":
                idle = Printed(host, mask, None, mode=mode)
                assert len(diff(idle, p)) == cost and len(diff(idle, last)) == 3 * cost
                assert len(diff(p, last)) == 4 * cost
            print("One failed clause", mode, mask, lost, flush=True)
        assert len(diff(*first)) == 2 * cost
        print(mode, "first query all edits", len(edits), flush=True)


if __name__ == "__main__":
    h = Support.small(3)
    pins()
    truth(h)
    repeated(h)
    prints(h)
