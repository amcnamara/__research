"""Reduce binary activation equations modulo the columns of all free source bits.

A row is 2*coefficients + right_side. All coordinates are zero based.
"""
from itertools import product

from one_hot_hashes_at_a_given_right_side import (
    lift, original_trial, parity, works,
)


def split(rows, columns):
    """Reduced rows, pivots and a reversible row-operation log."""
    data = list(rows)
    pivots, log = [], []
    for j in columns:
        i = len(pivots)
        bit = 2 << j
        pivot = next((s for s in range(i, len(data)) if data[s] & bit), None)
        if pivot is None:
            continue
        data[pivot], data[i] = data[i], data[pivot]
        log.append((i, pivot, True))
        for t in range(len(data)):
            if i != t and data[t] & bit:
                data[t] ^= data[i]
                log.append((t,i,False))
        pivots.append(j)
    return data, pivots, log


def restore(data, log):
    data = list(data)
    for i, j, swap in reversed(log):
        if swap:
            data[i], data[j] = data[j], data[i]
        else:
            data[i] ^= data[j]
    return tuple(data)


def extend_hash(original, n, f, free, extra):
    """Inject given original equations at the beginning of the residual.

    For an ordinary request use iid uniform free rows (f bits) and exactly f
    independent extra rows (n+1 bits). No rank conditioning or random retries.
    """
    assert len(free) == len(original)+f and len(extra) == f
    data, pivots, log = split([d << (n+1) for d in free],range(n,n+f))
    low = list(extra[:len(pivots)])+list(original)+list(extra[len(pivots):])
    return restore([h ^ tag for h,tag in zip(data,low,strict=True)],log)


def fill(data, pivots, x):
    """Set nonpivots as in x. Requires zero at pivot positions."""
    for row, j in zip(data[:len(pivots)],pivots,strict=True):
        assert not (x >> j & 1)
        x |= parity((2*x+1) & row) << j
    return x


def signed_blocks(p):
    groups = {}
    for row in p.source:
        key = tuple(sorted(abs(i)-1 for i in row))
        groups.setdefault(key,set()).add(sum(1 << j for j in key if -j-1 in row))
    names = [j for triple in groups for j in triple]
    if len(set(names)) != len(names):
        raise ValueError("overlapping triples")
    choices = {}
    for group, forbidden in groups.items():
        values = [sum(1 << j for j,bit in zip(group,v,strict=True) if bit)
                  for v in product(range(2),repeat=3)]
        allowed = tuple(x for x in values if x not in forbidden)
        if not any({u ^ (1 << j) for j in group} == set(allowed) for u in values):
            raise ValueError("not one-hot")
        choices[group] = allowed
    return choices, sorted(set(range(p.names))-set(names))


def syndrome(rows, x):
    return sum(parity((row >> 1) & x) << i for i,row in enumerate(rows))


def cheap(p, rows, limit):
    """Return (mode, certified word or None). Modes can reject dead cells."""
    groups, free = signed_blocks(p)
    data, pivots, _ = split(rows, free)
    rest = data[len(pivots):]
    if len(rest) <= limit:
        table = {0: 0}
        for group in groups.values():
            table = {s ^ syndrome(rest,x): y | x
                     for s,y in table.items() for x in group}
        goal = sum((row & 1) << i for i,row in enumerate(rest))
        if goal not in table:
            return "few rows", None
        return "few rows", fill(data,pivots,table[goal])
    if len(groups) <= limit:
        for choice in product(*groups.values()):
            x = sum(choice)
            if works(rest,x):
                return "few blocks", fill(data,pivots,x)
        return "few blocks", None
    hull = list(rows)
    for group, allowed in groups.items():
        hull.append(sum(2 << j for j in group) | parity(allowed[0]))
    data, pivots, _ = split(hull, range(p.names))
    if 1 in data:
        return "inconsistent", None
    remaining = sorted(set(range(p.names))-set(pivots))
    if len(remaining) > limit:
        return "decline", None
    for code in range(1 << len(remaining)):
        y = sum(1 << j for i,j in enumerate(remaining) if code >> i & 1)
        x = fill(data,pivots,y)
        if p.verified(x):
            return "few directions", x
    return "few directions", None


def public_answer(n, arms, limit, rng):
    """Either witness the reported bit or use an independent fair fallback."""
    p, h, rows, mask, z = original_trial(n,arms,allow_free=True)
    mode, x = cheap(p,rows,limit)
    if x is None:
        return mode, rng.getrandbits(1), None
    word,bit,full = lift(p,h,rows,mask,z,x,arms)
    return mode, bit, (word,full)
