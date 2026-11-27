"""Exact independent-bond controls for signed terminal inference."""

from fractions import Fraction as F
from itertools import combinations


def components(vertices, edges):
    remaining = set(vertices)
    result = []
    while remaining:
        start = remaining.pop()
        part, queue = {start}, [start]
        while queue:
            u = queue.pop()
            for a, b in edges:
                v = b if a == u else a if b == u else None
                if v in remaining:
                    remaining.remove(v)
                    part.add(v)
                    queue.append(v)
        result.append(part)
    return result


def xor_masks(left, right):
    return sum(1 << k for k in (0, 1) if any(
        left & (1 << i) and right & (1 << (i ^ k)) for i in (0, 1)))


def block_mask(vertices, edges, s, t):
    part = next(u for u in components(vertices, edges) if s in u)
    if t not in part:
        return 0
    edges = [(a, b) for a, b in edges if a in part and b in part]
    for cut in part:
        pieces = components(part - {cut}, edges)
        if len(pieces) <= 1:
            continue
        left = next((p for p in pieces if s in p), None)
        right = next((p for p in pieces if t in p), None)
        if left is None or right is None or left == right:
            return block_mask((left or right) | {cut}, edges, s, t)
        return xor_masks(block_mask(left | {cut}, edges, s, cut),
                         block_mask(right | {cut}, edges, cut, t))
    color, stack = {s: 0}, [s]
    while stack:
        u = stack.pop()
        for a, b in edges:
            if u not in (a, b):
                continue
            v = a ^ b ^ u
            if v not in color:
                color[v] = color[u] ^ 1
                stack.append(v)
            elif color[v] == color[u]:
                return 3
    return 1 << color[t]


def dfs_mask(edges, s, t, used=frozenset()):
    if s == t:
        return 1
    used = used | {s}
    result = 0
    for a, b in edges:
        if s in (a, b):
            v = a ^ b ^ s
            if v not in used:
                result |= xor_masks(2, dfs_mask(edges, v, t, used))
    return result


def spin(n, edges, s, t, c):
    z = numerator = 0
    for word in range(1 << n):
        equal_edges = sum((((word >> a) ^ (word >> b)) & 1) == 0 for a, b in edges)
        weight = c ** equal_edges
        z += weight
        numerator += weight * (-1 if ((word >> s) ^ (word >> t)) & 1 else 1)
    return numerator / z


def skeleton(edges, s, t, p):
    law = [F(0)] * 4
    for mask in range(1 << len(edges)):
        count = mask.bit_count()
        opened = [e for i, e in enumerate(edges) if mask & (1 << i)]
        law[dfs_mask(opened, s, t)] += p**count * (1 - p)**(len(edges) - count)
    return law


def check_small():
    checks = masks = 0
    for n in (3, 4):
        pairs = list(combinations(range(n), 2))
        for graph in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if graph & (1 << i)]
            for s, t in pairs:
                assert block_mask(set(range(n)), edges, s, t) == dfs_mask(edges, s, t)
                masks += 1
                for c in (F(1, 2), F(2, 3)):
                    law = skeleton(edges, s, t, 1-c)
                    corr = spin(n, edges, s, t, c)
                    assert sum(law) == 1
                    for parity, sign in ((1, 1), (2, -1)):
                        q = law[parity] + law[3]
                        assert sign*corr <= q/(2-q)
                    checks += 1
    # Biconnected pieces of different parity and an irrelevant odd triangle.
    edges = [(0,1), (0,2), (2,3), (3,1), (1,4), (4,5), (5,1),
             (4,6), (6,7), (7,4)]
    for s, t in combinations(range(8), 2):
        assert block_mask(set(range(8)), edges, s, t) == dfs_mask(edges, s, t)
        masks += 1
    return checks, masks


def compose(left, right, parallel):
    law = [F(0)] * 4
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            k = i | j if parallel else xor_masks(i, j)
            law[k] += x*y
    return law


def switches():
    edge = [(0,1)]
    diamond = [(0,2), (0,3), (1,2), (1,3), (2,3)]
    assert spin(2, edge, 0, 1, F(1, 2)) == -F(1, 3)
    assert spin(4, diamond, 0, 1, F(1, 2)) == F(3, 19)
    path = skeleton([(0,2), (2,1)], 0, 1, F(1, 2))
    laws = []
    for network, x in ((edge, -F(1, 27)), (diamond, F(1, 57))):
        bare = skeleton(network, 0, 1, F(1, 2))
        assert bare[0] == F(1, 2)
        branch = compose(bare, path, False)
        total = [1, 0, 0, 0]
        for _ in range(200):
            total = compose(total, branch, True)
        assert total[0] == F(7, 8)**200
        ratio = ((1+x)/(1-x))**200
        assert abs((ratio-1)/(ratio+1)) > F(99, 100)
        laws.append(total)
    return laws


def shield_checks(switch_laws):
    # Conditional parity once a superedge with two even paths and one odd opens.
    p, count = F(1, 2), 2
    opened_even = 1 - (1 - p*p)**count
    opened_odd = p**3
    connected = 1 - (1 - opened_even)*(1 - opened_odd)
    ambiguous = opened_even*opened_odd / connected
    local = [0, opened_even*(1-opened_odd)/connected,
             opened_odd*(1-opened_even)/connected, ambiguous]
    current = [0, 1, 0, 0]
    for length in range(1, 65):
        current = compose(current, local, False)
        assert current[3] == 1-(1-ambiguous)**length
        left, right = [compose(switch, current, False) for switch in switch_laws]
        assert left[0] == right[0]
        tv = sum(abs(x-y) for x, y in zip(left, right))/2
        assert tv <= 2*(1-ambiguous)**length
    return length


if __name__ == '__main__':
    bounds, masks = check_small()
    levels = shield_checks(switches())
    print(f'{bounds} exact signs bounded, {masks} simple-path masks, '
          f'two matched 200-branch switches, {levels} conditional parity comparisons.')
