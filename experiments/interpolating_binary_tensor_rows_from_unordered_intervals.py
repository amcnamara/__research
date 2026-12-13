"""Permutation-invariant interval observations for affine tensor interpolation."""

from functools import reduce
from operator import xor

from interpolating_a_prescribed_tensor_at_the_forced_ranks import (
    Refusal, Unordered, by_positions, coeff, require,
)


def runs(m):
    """Contiguous intervals of field-form masks, with no singleton."""
    if m < 4:
        raise ValueError("need at least four binary mask bits")
    return [0, 2, 5, 7] + [(1 << j)+1 for j in range(3, m)] + [1 << m]


def prefix_mask(endpoint):
    return (0, endpoint-1, 1, endpoint)[endpoint % 4]


def intervals(names, before, after, keep):
    """Connected components of incomparability, restricted to the named ranks."""
    remaining = sum(1 << i for i, v in enumerate(names) if v in keep)
    parts = []
    while remaining:
        work = remaining & -remaining
        part = 0
        while work:
            x = work & -work
            i = x.bit_length()-1
            part |= x
            remaining ^= x
            work = (work ^ x) | (remaining & ~(before[i] | after[i]))
        parts.append(part)
    active = sum(parts)
    parts.sort(key=lambda p: (before[(p & -p).bit_length()-1] & active).bit_count())
    done = 0
    for p in parts:
        ids = [i for i in range(len(names)) if p >> i & 1]
        require(all(done & before[i] == done for i in ids), "overlapping intervals")
        yield tuple(names[i] for i in ids)
        done |= p


def small_observations(k, *, singletons=False):
    """Ignore tied majority cells by erasing their whole interval."""
    def rows(names, before, after, pool):
        # In the four-form layout the first 16 positions are exactly the
        # omitted zero rows. Restrict comparisons to the 48 traced labels.
        start = 16
        for group in intervals(names, before, after, pool):
            stop = start+len(group)
            if ((len(group) == 1 or not singletons)
                    and all(2*pool[x][1] < k for x in group)):
                row = reduce(xor, (coeff(i//16, i//4 % 4, i % 4)
                                   for i in range(start, stop)), 0)
                value = reduce(xor, (pool[x][0] for x in group), 0)
                yield row, value
            start = stop
        require(start == 64, "incomplete intervals")
    return rows


def read(rows, address, mark, stats):
    """Only the shuffled matrix, address and mark are needed by this small entry."""
    try:
        require(len(rows) % 136 == 0, "size")
        physical = Unordered(rows, address, mark)
        k = len(rows)//68
        args = (physical.paths, physical.big, physical.trace(k), k, physical.marker)
        stats["paths"] = sorted(sum(map(len, p)) for p in physical.paths)
        stats["ties"] = sum(2*r == k for _, r in args[2].values())
        for comparison, observe in (("all singletons", None),
                                    ("active singletons", small_observations(k, singletons=True))):
            old = {}
            result = by_positions(*args, old, observations=observe)
            stats[comparison] = result, old["trials"]
        return by_positions(*args, stats, observations=small_observations(k))
    except (ValueError, IndexError, KeyError, Refusal):
        return None
