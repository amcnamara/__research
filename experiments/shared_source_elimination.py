"""Recover a signed cut from scrambled ternary clauses and lift a minimum raw word."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random


def local(word, sites):
    return sum(((word >> site) & 1) << j for j, site in enumerate(sites))


def raw_loss(word, clauses):
    return sum(local(word, sites) == bad for sites, bad in clauses)


def torus(side, mode):
    p = side*side
    rng = Random(side+100*mode)
    def site(r, c):
        return (r % side)*side + (c % side)
    clauses = []
    for row in range(side):
        for col in range(side):
            i = site(row, col)
            north, east, south, west = (site(row+1, col), site(row, col+1),
                                        site(row-1, col), site(row, col-1))
            for j, demand in ((north, 1), (east, 1), (south, 0), (west, 0)):
                # Forbid port=demand and hidden b=1-demand.
                for mask in (0, 1):
                    bad = (mask ^ (1-demand)) | (mask << 1) | (demand << 2)
                    clauses.append(((p+i, i, j), bad))
            desired = ((row+col) % 2, row % 2, rng.randrange(2))[mode]
            for two in range(4):
                clauses.append(((i, east, north), (1-desired) | (two << 1)))
    flips = rng.randrange(1 << (2*p))
    names = list(range(2*p))
    rng.shuffle(names)
    result = []
    for sites, bad in clauses:
        bad ^= local(flips, sites)
        order = list(range(3))
        rng.shuffle(order)
        result.append((tuple(names[sites[k]] for k in order), local(bad, order)))
    rng.shuffle(result)
    return result


def switched_cut(clauses):
    """Use only the raw variable numbers, scope lists and forbidden words."""
    degree = Counter(i for sites, bad in clauses for i in sites)
    hidden = {i for i, d in degree.items() if d == 8}
    attached, fields = defaultdict(list), defaultdict(list)
    for scope, bad in clauses:
        eligible = hidden.intersection(scope)
        if eligible:
            assert len(eligible) == 1
            attached[next(iter(eligible))].append((scope, bad))
        else:
            ordered = tuple(sorted(scope))
            value = sum(((bad >> scope.index(s)) & 1) << j for j, s in enumerate(ordered))
            fields[ordered].append(value)

    masks, signed_arcs = {}, []
    for y, rows in attached.items():
        common = set.intersection(*(set(scope) for scope, bad in rows)) - {y}
        assert len(common) == 1
        mask = masks[y] = next(iter(common))
        collapsed = defaultdict(Counter)
        for scope, bad in rows:
            j = next(i for i in scope if i not in (y, mask))
            bit = lambda i: (bad >> scope.index(i)) & 1
            collapsed[j][bit(j), bit(y)^bit(mask), bit(mask)] += 1
        for j, values in collapsed.items():
            assert len(values) == 2 and len({(a, b) for a, b, _ in values}) == 1
            a, b, _ = next(iter(values))
            assert values[a, b, 0] == values[a, b, 1] == 1
            signed_arcs.append((j, y, a, b))

    # On the control, all four rows of a unary packet share the same scope.
    unary = []
    for scope, values in fields.items():
        assert len(set(values)) == len(values) == 4
        fixed = [(site, (values[0] >> j) & 1) for j, site in enumerate(scope)
                 if len({(v >> j) & 1 for v in values}) == 1]
        assert len(fixed) == 1
        unary.append(fixed[0])

    adj = defaultdict(list)
    for i, j, a, b in signed_arcs:
        parity = 1 ^ a ^ b
        adj[i].append((j, parity))
        adj[j].append((i, parity))
    gauge = {}
    for root in degree:
        if root in gauge:
            continue
        gauge[root] = 0
        queue = deque([root])
        while queue:
            i = queue.popleft()
            for j, parity in adj[i]:
                expected = gauge[i] ^ parity
                if j in gauge:
                    assert gauge[j] == expected
                else:
                    gauge[j] = expected
                    queue.append(j)

    source, sink = -1, -2
    caps = defaultdict(lambda: defaultdict(int))
    def arc(i, j):
        caps[i][j] += 1
        caps[j][i] += 0
    for i, j, a, b in signed_arcs:
        assert (a ^ gauge[i]) != (b ^ gauge[j])
        arc(i, j) if a ^ gauge[i] else arc(j, i)
    for i, bit in unary:
        arc(i, sink) if bit ^ gauge[i] else arc(source, i)

    flow = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            i = queue.popleft()
            for j, cap in caps[i].items():
                if cap and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if sink not in parent:
            break
        path = []
        j = sink
        while j != source:
            i = parent[j]
            path.append((i, j))
            j = i
        delta = min(caps[i][j] for i, j in path)
        for i, j in path:
            caps[i][j] -= delta
            caps[j][i] += delta
        flow += delta
    bits = {i: int(i in parent) ^ gauge[i] for i in degree}
    for y, mask in masks.items():
        bits[y] ^= bits[mask]
    word = sum(b << i for i, b in bits.items())
    assert raw_loss(word, clauses) == flow
    return flow, word


def hinge(word):
    return min((word & 3).bit_count(), 2-(word >> 2).bit_count())


def local_control():
    mixed = 0
    for i, j in combinations(range(4), 2):
        for base in range(16):
            if base & ((1 << i) | (1 << j)):
                continue
            diff = hinge(base) + hinge(base | (1<<i) | (1<<j)) - hinge(base | (1<<i)) - hinge(base | (1<<j))
            assert diff <= 0
            mixed += 1
    assert sum((-1)**w.bit_count()*hinge(w) for w in range(16)) == 2
    changes = set()
    for ports in range(16):
        a, b = (ports & 3).bit_count(), 2-(ports >> 2).bit_count()
        costs = [b if (y ^ z) else a for z, y in product((0, 1), repeat=2)]
        changes.add(costs[0]+costs[3]-costs[1]-costs[2])
        assert min(costs) == hinge(ports)
    assert {-4, 4} <= changes
    return mixed


def general_control():
    rng = Random(50982)
    conditional = 0
    for _ in range(40):
        nx, ny = 4, 2
        clauses = []
        for y in range(nx, nx+ny):
            for j in range(6):
                a, b = rng.sample(range(nx), 2)
                clauses.append(((y, a, b), rng.randrange(8)))
        clauses.append(((0, 1, 2), rng.randrange(8)))
        table = []
        for x in range(1 << nx):
            costs = [[0, 0] for y in range(ny)]
            for (y, a, b), f in clauses[:-1]:
                if local(x, (a, b)) == f >> 1:
                    costs[y-nx][f & 1] += 1
            lifted = x
            for j, (left, right) in enumerate(costs):
                lifted |= int(right < left) << (nx+j)
            score = raw_loss(lifted, clauses)
            assert score == min(raw_loss(x | y<<nx, clauses) for y in range(1<<ny))
            table.append(score)
            conditional += 1
        signs = []
        for i, j in combinations(range(nx), 2):
            ij = 1<<i | 1<<j
            values = {table[x]+table[x|ij]-table[x|1<<i]-table[x|1<<j]
                      for x in range(1<<nx) if x & ij == 0}
            if min(values) < 0:
                signs.append((i, j, 0))
            if max(values) > 0:
                signs.append((i, j, 1))
        for deleted in sorted(range(1<<nx), key=int.bit_count):
            gauges = [g for g in range(1<<nx)
                      if all((deleted & ((1<<i) | (1<<j))) or
                             (((g >> i) ^ (g >> j)) & 1) == b for i, j, b in signs)]
            if gauges:
                gauge = gauges[0]
                break
        for i, j in combinations(range(nx), 2):
            ij = 1<<i | 1<<j
            if deleted & ij:
                continue
            for x in range(1<<nx):
                if not x & ij:
                    assert table[x ^ gauge]+table[(x | ij) ^ gauge] <= (
                        table[(x | 1<<i) ^ gauge]+table[(x | 1<<j) ^ gauge])
    for a, b, c in product((0, 1), repeat=3):
        costs = [int(not (a or b or y)) + int(not ((1-y) or c or a))
                 + int(not ((1-y) or c or (1-a))) for y in (0, 1)]
        assert min(costs) == int(not (a or b or c))
    return conditional


if __name__ == '__main__':
    print('Independent-class exact conditional minima:', general_control())
    print('Quartic hinge mixed differences:', local_control())
    for side in (4, 8, 12):
        scores = []
        for mode in range(3):
            clauses = torus(side, mode)
            optimum, word = switched_cut(clauses)
            assert len(clauses) == 12*side**2
            if mode < 2:
                assert optimum == (0, side**2//2)[mode]
            scores.append(optimum)
        print(f'{side}x{side} scrambled source, actual optima for checkerboard/stripe/random fields:', *scores)
