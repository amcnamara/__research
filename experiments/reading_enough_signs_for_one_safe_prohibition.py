"""From the signed chronological bans alone, recover the paths,
linear gates, and the parity equations implicit in guarded triples.

First call on the initialized matching. All site names in a clause are
one-based. The stored ban coordinates are zero-based.
"""

from collections import defaultdict
from itertools import product

from choosing_a_pair_without_finding_a_propagation_witness import pivots, reduce_bit
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
)


def ends(b):
    i, j, s, t = b
    assert i < j and s in (0, 1) and t in (0, 1)
    return (i + 1) * (2 * s - 1), (j + 1) * (2 * t - 1)


def open_paths(H, J):
    """Find a block of two implications per guard and then complete paths.
    Each path starts and ends in its own closing triple."""
    common = set(ends(J[0])) - set(ends(J[1]))
    first = -next(iter(common))
    fixed = {}
    i = 0
    while True:
        a, b = map(ends, J[i : i + 2])
        same = set(a) & set(b)
        if len(same) != 1:
            break
        dev = next(iter(same))
        if J[i] != avoid(dev, -first) or J[i + 1] != avoid(dev, -1):
            break
        assert abs(dev) not in fixed and 1 <= abs(dev) <= H
        fixed[abs(dev)] = int(dev < 0)
        i += 2
    starts = [a - 2 for a in sorted(fixed) if not fixed[a]]
    assert first == starts[0] and len(starts) >= 2
    paths = []
    link = dict(fixed)
    for k, x in enumerate(starts, 1):
        p = [x]
        while True:
            last = p[-1]
            a, b = ends(J[i])
            i += 1
            if b == last:
                a, b = b, a
            assert a == last and 1 <= abs(b) <= H and abs(b) not in link
            p.append(-b)
            if b == x + 1:
                break
        for v in p:
            assert abs(v) not in link
            link[abs(v)] = k if v > 0 else -k
        paths.append(p)
    assert paths[0][1] == -1 and len(link) == H and i == len(J)
    assert all(v > 0 for v in starts)
    rows = []
    leading = 0
    for a, b, c in matching(H):
        if c in fixed and fixed[c] == 0:
            continue
        if any(fixed.get(v) == 1 for v in (a, b, c)):
            if not rows:
                leading += 1
            continue
        assert all(v not in fixed for v in (a, b, c))
        rows.append((link[a], link[b], link[c]))
    return paths, fixed, leading, rows


def resolve(rows, count, log=None):
    """A group covers if some clause always triggers. Only five control
    names are needed per group. Bit zero of a form stores its constant."""
    forms = {i: 1 << i for i in range(1, count + 1)}
    offset = 0
    while offset + 4 <= len(rows):
        group = rows[offset : offset + 4]
        u, v, w = map(abs, group[0])
        if any(tuple(map(abs, t)) != (u, v, w) for t in group):
            break
        par = {tuple(int(j < 0) for j in t) for t in group}
        assert len(par) == 4 and all(sum(t) % 2 for t in par)
        assert w not in forms
        forms[w] = forms[u] ^ forms[v]
        offset += 4
    obs = defaultdict(list)
    for i, j, t in rows[offset:]:
        a, b, c = int(i < 0), int(j < 0), int(t > 0)
        assert 1 <= abs(i) <= count and 1 <= abs(j) <= count
        equation = forms[abs(t)] ^ forms[abs(i)] ^ forms[abs(j)] ^ a ^ b ^ c
        obs[equation].append((abs(i), a, abs(j), b))
    for guards in obs.values():
        labels = sorted({x for i, _, j, _ in guards for x in (i, j)})
        assert len(labels) <= 5
        for bits in product((0, 1), repeat=len(labels)):
            p = dict(zip(labels, bits, strict=True))
            assert any(p[i] == a and p[j] == b for i, a, j, b in guards)
    B = pivots(obs)
    assert 0 not in B and len(B) == count
    if log is not None:
        log.append((count, offset // 4, len(obs), len(rows) - offset))
    x = sum((reduce_bit(B, 1 << i) & 1) << i for i in range(1, count + 1))
    return {i: (x & v).bit_count() % 2 for i, v in forms.items()}


def solve(H, J, width=0, log=None):
    paths, fixed, count, rows = open_paths(H, J)
    assert min(len(paths) - 1, H - len(fixed) - max(map(len, paths))) > width
    values = resolve(rows, count, log)
    word = fixed.copy()
    for k, p in enumerate(paths, 1):
        for j in p:
            word[abs(j)] = values[k] ^ int(j < 0)
    y = tuple(word[j] for j in range(1, H + 1))
    assert holds(y, matching(H)) and holds(y, [clause(*b) for b in J])
    i, j = paths[0][0] - 1, paths[1][0] - 1
    return y, (i, j, 1 - y[i], y[j])


def read(H, J, width=0, log=None):
    """A refusal leaves the instance open. Python assertions must be enabled."""
    try:
        return solve(H, J, width, log)
    except (AssertionError, KeyError, IndexError, StopIteration, ValueError, TypeError):
        return None
