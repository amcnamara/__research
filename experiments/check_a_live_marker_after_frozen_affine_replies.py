"""Conditional signs on all three-bit prefixes and the same physical print."""

from collections import Counter
from itertools import product

from check_affine_marker_queries_on_signed_demand_rows import (
    forbid,
    lift,
    project,
    simultaneous,
)
from check_common_zeros_against_four_numbered_demand_rows import paper
from one_common_pair_of_checks_for_all_affine_marker_queries import AffinePrint, outer


def adaptive():
    bits = tuple(product(range(2), repeat=3))
    calls = Counter()
    leaves = 0
    for mask in range(256):
        f = [forbid(x) for i, x in enumerate(bits) if mask >> i & 1]
        honest = {x for i, x in enumerate(bits) if not mask >> i & 1}
        s = outer(3, f)
        possible = {()}
        for i in range(3):
            next_set = set()
            for prefix in product(range(2), repeat=i):
                counts = [simultaneous(s, i, b, fixed=prefix) for b in (0, 1)]
                assert counts == [sum(x[: i + 1] == prefix + (b,) for x in honest) for b in (0, 1)]
                options = tuple(b for b in (0, 1) if counts[b])
                calls[len(options)] += 1
                if prefix in possible:
                    next_set.update(prefix + (b,) for b in options)
            possible = next_set
        assert possible == honest
        leaves += len(possible)
    print("All prefix calls", calls, "leaves", leaves, flush=True)
    f = [forbid(x) for x in bits if x not in ((0, 0, 0), (1, 1, 1))]
    s = outer(3, f)
    fake = (0, 0, 1)
    assert all(simultaneous(s, i, b) for i, b in enumerate(fake))
    assert not simultaneous(s, 2, 1, fixed=(0, 0))


def edits(a, b):
    assert a.header == b.header and a.pools == b.pools and a.mask == b.mask
    changes = Counter()
    for before, after in zip(a.packets, b.packets, strict=True):
        q, r, l = before
        assert (q, r[1:], l) == (after[0], after[1][1:], after[2])
        if before != after:
            _, t, _, names = paper(q, len(r))
            count = int((abs(t) == names[0]).sum())
            assert count == 2 * q
            changes[q] += count
    return changes


def wire():
    words = tuple(product(range(2), repeat=3))
    target = (0, 1, 0)
    f = [forbid(x) for x in words if x != target]
    s = outer(3, f)
    neutral = AffinePrint(s, None)
    for i in range(3):
        pins = target[:i]
        current = AffinePrint(s, i, fixed=pins)
        assert edits(neutral, current) == Counter(
            {3: 6 * (1 + pins.count(0)), 5: 10 * (1 + pins.count(1))}
        )
        for trial in (0, 1):
            project(current, s, i, trial, fixed=pins)
        if i:
            lift(current, s, f, target, i, target[i], fixed=pins)
        print("Prefix", pins, edits(neutral, current), flush=True)


if __name__ == "__main__":
    adaptive()
    wire()
