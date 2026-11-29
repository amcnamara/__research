"""Peel a fixed set of relative source signs from the initially mixed literal rows."""

from collections import defaultdict, deque
from random import Random


def singleton_rows(rows, seed):
    """Return each initial mixed row as (singleton, other site, other site)."""
    if seed < 0:
        raise ValueError("expected a nonnegative source word")
    data = seed.to_bytes((seed.bit_length()+7)//8, 'little')
    supports = []
    for row in rows:
        names = tuple(map(abs, row))
        if len(names) != 3 or 0 in names or len(set(names)) != 3:
            raise ValueError("expected three distinct named sites in each row")
        values = []
        for lit, name in zip(row, names):
            byte, offset = divmod(name-1, 8)
            bit = (data[byte] >> offset) & 1 if byte < len(data) else 0
            values.append(bit ^ (lit < 0))
        weight = sum(values)
        if weight in (1, 2):
            head = values.index(int(weight == 1))
            supports.append((names[head], names[(head+1) % 3], names[(head+2) % 3]))
    return supports


def peel_singleton_core(rows, seed, minimum=48):
    """Retain the largest set where every site heads enough entirely internal mixed rows."""
    if minimum < 1:
        raise ValueError("expected a positive minimum number of rows")
    rows = tuple(rows)
    remaining = {abs(v) for row in rows for v in row}
    supports = singleton_rows(rows, seed)
    counts = dict.fromkeys(remaining, 0)
    affected = defaultdict(list)
    for index, (head, a, b) in enumerate(supports):
        counts[head] += 1
        affected[a].append(index)
        affected[b].append(index)
    live = bytearray([1])*len(supports)
    queue = deque(v for v in remaining if counts[v] < minimum)
    while queue:
        v = queue.popleft()
        remaining.remove(v)
        for index in affected[v]:
            if live[index]:
                live[index] = 0
                head = supports[index][0]
                counts[head] -= 1
                if counts[head] == minimum-1 and head in remaining:
                    queue.append(head)
    return frozenset(remaining)


def latin_fixture():
    """The 960-site positive/complementary witness fixture, with one initially free site."""
    q = 320
    rng = Random(58719)
    bits = [0, 1]*(3*q//2)
    rng.shuffle(bits)
    rows = []
    for a in range(q):
        for b in range(q):
            sites = (a, q+b, 2*q+(a+b) % q)
            raw = sum(bits[v] << j for j, v in enumerate(sites))
            corner = rng.randrange(1, 7)
            while a == 0 and (raw ^ corner) in (1, 6):
                corner = rng.randrange(1, 7)
            rows.append(tuple(-(v+1) if (corner >> j) & 1 else v+1 for j, v in enumerate(sites)))
    return tuple(rows), sum(bit << i for i, bit in enumerate(bits))
