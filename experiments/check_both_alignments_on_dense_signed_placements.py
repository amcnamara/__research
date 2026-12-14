"""Check the cover and literal extensions on both indicated quinary exchanges."""

from collections import Counter
from hashlib import sha256
from itertools import product
from random import Random

import numpy as np
from check_common_zeros_against_four_numbered_demand_rows import (
    banks,
    complete,
    group_law,
    paper,
)
from dense_checks_on_numbered_demand_intervals import Dense, checks, columns
from joint_cover_on_reindexed_demand_checks import assignment, centered, solve


def fill_bank(x, side):
    """Emit in original order even when recovered members arrived permuted."""
    first = np.flatnonzero(np.array(x) == side)[:60]
    second = np.flatnonzero(np.array(x) != side)[:60]
    assert len(first) == len(second) == 60
    positions = np.concatenate([first, second])
    private = np.zeros((120, 264), dtype=np.uint8)
    private[np.arange(120), positions] = 1
    private[:, 133:] = positions[:, None] <= np.arange(1, 132)
    return private.reshape(-1)


def extend(p, mark, raw):
    """Given actual raw variable values at the selected site labels only.

    Use the indexed base-printer layout for the completion. Renaming does
    not reorder the controls, the token leaves or the clause stream.
    """
    assert set(raw) == set(p.ids) and set(raw.values()) <= {0, 1}
    x = [int(raw[2 * abs(i) - 1]) ^ int(i < 0) for i in p.mask]
    ctrl = p.controls(mark, x)
    assert set(ctrl) == set(range(1, p.start))
    costs = [sum(len(paper(q, len(row))[2]) for q, row, _ in p.packets), len(p.pools) * 120 * 264]
    word = np.full(p.start + sum(costs), 2, dtype=np.uint8)
    for j, v in ctrl.items():
        word[j] = v
    assert all(word[(name + 1) // 2] == bit for name, bit in raw.items())

    def score(rows):
        assert ((word[abs(rows)] == (rows > 0)).any(axis=1)).all()
        return len(rows)

    count = score(np.array(p.header, dtype=np.int32))
    start = p.start
    for q, signal, _ in p.packets:
        _, template, private, names = paper(q, len(signal))
        mapping = np.zeros(max(max(private), max(names)) + 1, dtype=np.int32)
        mapping[names] = signal
        mapping[3] = 3
        end = start + len(private)
        mapping[private] = np.arange(start, end)
        local = tuple(ctrl[abs(i)] ^ int(i < 0) for i in signal)
        word[start:end] = complete(q, local)
        count += score(mapping[abs(template)] * np.sign(template))
        start = end
    assert start == p.start + costs[0]
    for g, side in zip(p.pools, p.swaps, strict=True):
        rows, _ = banks(side, 0)
        bits = fill_bank([x[i] for i in g], side)
        end = start + len(bits)
        mapping = np.zeros(137 + len(bits), dtype=np.int32)
        mapping[3] = 3
        mapping[4:137] = [p.mask[j] for j in g]
        mapping[137:] = np.arange(start, end)
        word[start:end] = bits
        count += score(mapping[abs(rows)] * np.sign(rows))
        start = end
    assert start == len(word) and word[1:].max() == 1
    assert word[1] == word[2] == mark
    print(
        "Literal",
        p.sign,
        mark,
        len(p.packets),
        start - 1,
        count,
        sha256(word[1:]).hexdigest()[:16],
        flush=True,
    )
    return word, count


def relabel(p, seed):
    rng = Random(seed)
    groups = []
    for pool in p.pools:
        flip = rng.randrange(2)
        group = [(p.ids[j], int(p.mask[j] > 0) ^ flip) for j in pool]
        rng.shuffle(group)
        groups.append(group)
    rng.shuffle(groups)
    return groups


def trial(move, sign):
    original = columns()
    original[5][0], original[5][move] = original[5][move], original[5][0]
    m = {q: checks(q, c) for q, c in original.items()}
    p = Dense(m, sign)
    groups = relabel(p, 9170824 + move + sign)
    stats = {}
    projected = p.numbered(1 - sign, stats)
    recovered = centered(groups, projected)
    out = solve(recovered, len(groups))
    counts = Counter(
        (x & y).bit_count() for x, y in product(*(group_law(q, original[q]) for q in (3, 5)))
    )
    assert out.dimensions == (5, 4) and out.profiles == (121, 156)
    assert out.uncovered == counts[0] == move - 1
    assert counts[1] == (30 if move == 1 else 25)
    print(
        "Cover",
        move,
        sign,
        out.dimensions,
        out.profiles,
        out.uncovered,
        counts[1],
        stats["modular clauses"],
        flush=True,
    )
    try:
        centered(groups, p.numbered(sign, {}))
    except ValueError as e:
        assert "W=-1" in str(e)
    else:
        raise AssertionError("other mark is not centered in this example")
    actual = p.word([13 * sign] * len(groups))
    raw0 = {p.ids[i]: x ^ int(p.mask[i] < 0) for i, x in enumerate(actual)}
    honest, nrows = extend(p, sign, raw0)
    if out.excess is None:
        assert move == 1
        return
    raw = assignment(groups, out.excess)
    assert all(
        (row.get((), 0) + sum(value * raw[key[0]] for key, value in row.items() if key)) % q == 0
        for q, rows in projected.items()
        for row in rows
    )
    assert set(out.excess) <= set(range(14))
    diff = sum(x != raw[label] for label, x in raw0.items())
    other, total = extend(p, 1 - sign, raw)
    assert total == nrows and len(other) == len(honest)
    assert diff > 0
    print("Changed", move, sign, diff, int(np.count_nonzero(other != honest)), flush=True)


def small():
    # Trivial kernels, dependent checks and nonzero affine offsets.
    for side in (0, 1):
        for d in range(14):
            x = [int(i < 60 + d) for i in range(133)]
            assert np.array_equal(fill_bank(x, side), banks(side, d)[1])
    assert solve({3: [[1], [2]], 5: [[1]]}, 1).excess is None
    assert solve({3: [[1]], 5: []}, 1).excess == (5,)
    assert solve({3: [], 5: []}, 1).excess == (0,)
    print("Small OK", flush=True)


if __name__ == "__main__":
    small()
    for move in (2, 1):
        for sign in (0, 1):
            trial(move, sign)
