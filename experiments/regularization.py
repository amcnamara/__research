"""Finite checks for pole-layer repair and the local affine-hull obstruction."""
from itertools import combinations
from random import Random

from branching_hits import fuse, inverse, mul


def xor_sum(values):
    out = 0
    for x in values:
        out ^= x
    return out


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def visible_checks():
    # Two basis directions and their sum, with a directed 3-cycle per column.
    g = 3
    n = 3 * g
    masks = [1 << i for i in range(n)]
    u = masks[0] ^ masks[1] ^ masks[g] ^ masks[g + 1]
    clauses = []
    for group in range(3):
        for i in range(g):
            source = masks[group * g + i]
            if group == 2 and i == 0:
                source ^= u
            clauses.append((source, masks[group * g + ((i + 1) % g)]))

    violations = [
        sum(((bool((y & a).bit_count() % 2) and not (y & b).bit_count() % 2) << i)
            for i, (a, b) in enumerate(clauses))
        for y in range(1 << n)
    ]
    feasible = [y for y, failed in enumerate(violations) if not failed]
    assert len(feasible) == 8
    assert all(any(failed == (1 << i) for failed in violations) for i in range(n))
    local = 0
    for count in range(3):
        for selected in combinations(range(n), count):
            mask = sum(1 << i for i in selected)
            assert rank(y for y, failed in enumerate(violations) if not (failed & mask)) == n
            local += 1

    grouped = []
    for subset in range(1 << 3):
        left = [x for i, row in enumerate(clauses) if subset & (1 << (i // g)) for x in row]
        right = [x for i, row in enumerate(clauses) if not subset & (1 << (i // g)) for x in row]
        grouped.append(rank(left) + rank(right) - rank(left + right))
    assert grouped == [0, 1, 1, 1, 1, 1, 1, 0]
    return local, n, len(feasible)


def guard_checks():
    # Three clusters, each guard followed by two auxiliary coordinates.
    guards = [1 << j for j in (0, 3, 6)]
    rows = []
    for group, guard in enumerate(guards):
        a, b = (1 << (3*group + j) for j in (1, 2))
        disturbance = guards[0] ^ guards[1] if group == 2 else 0
        rows.extend((guard, v) for v in (a, b, a ^ b ^ disturbance))
    violations = [
        sum(((((guard & y).bit_count() & 1) and not ((v & y).bit_count() & 1)) << i)
            for i, (guard, v) in enumerate(rows))
        for y in range(512)
    ]
    assert all(bool(failed) == any(y & guard for guard in guards)
               for y, failed in enumerate(violations))
    assert all((1 << i) in violations for i in range(len(rows)))
    local = 0
    for n in range(3):
        for selected in combinations(range(len(rows)), n):
            mask = sum(1 << i for i in selected)
            assert rank(y for y, failed in enumerate(violations) if not (failed & mask)) == 9
            local += 1
    # Signed literals encode the affine constant in their low bit.
    edges = {}
    for guard, value in rows:
        a, b = (guard << 1) | 1, value << 1
        for left, right in combinations((a, b, a ^ b), 2):
            edges.setdefault(left ^ 1, set()).add(right)
            edges.setdefault(right ^ 1, set()).add(left)
    nodes = set(edges) | {x for successors in edges.values() for x in successors}
    reachable = {}
    for v in nodes:
        seen, todo = {v}, [v]
        while todo:
            for x in edges.get(todo.pop(), ()):
                if x not in seen:
                    seen.add(x)
                    todo.append(x)
        reachable[v] = seen
    assert all(x == v or v not in reachable[x] for v in nodes for x in reachable[v])
    return local, len(nodes), violations.count(0)


def ten_message(xs, modulus):
    pairs = [
        fuse('parallel', (1 ^ xs[2*i], 1), (1 ^ xs[2*i+1], 1), modulus)
        for i in range(5)
    ]
    a = fuse('series', pairs[0], pairs[1][::-1], modulus)
    b = fuse('series', pairs[2], pairs[3][::-1], modulus)
    return fuse('parallel', fuse('parallel', a, b, modulus), pairs[4], modulus)


def two_layer_checks():
    modulus = 0x1053
    sums = [3, 6, 48, 96, 34]
    tags = []
    for i, d in enumerate(sums):
        u = 1 << (7 + i)
        tags.extend((u, u ^ d))
    possible = set(range(4096)) - set(tags)
    shift = next(v for v in possible if all((a ^ v) in possible for a in tags))
    tags += [a ^ shift for a in tags]
    ys = sorted(set(range(4096)) - set(tags))
    rng = Random(1122)
    recovered = 0
    values = set()
    for _ in range(128):
        def layer():
            y = rng.choice(ys)
            z = rng.randrange(1, 4096)
            return [mul(z, inverse(y ^ a, modulus), modulus) for a in tags]

        first = layer()
        a = ten_message(first[:10], modulus)
        b = ten_message(first[10:], modulus)[::-1]
        assert fuse('series', a, b, modulus) == (0, 0)
        second = [x ^ z for x, z in zip(first, layer())]
        a = ten_message(second[:10], modulus)
        b = ten_message(second[10:], modulus)[::-1]
        p, q = fuse('series', a, b, modulus)
        if p:
            recovered += 1
            values.add(mul(q, inverse(p, modulus), modulus))
        elif q:
            recovered += 1
            values.add(4096)
    assert recovered and len(values) >= 2
    return recovered, len(values)


if __name__ == '__main__':
    local, n, size = visible_checks()
    print(f'{local} local subsystems had full affine hull; {n} clauses essential; {size} global witnesses')
    local, nodes, size = guard_checks()
    print(f'guard construction: {local} local hulls full, {nodes} singleton implication components, {size} witnesses')
    recovered, projective = two_layer_checks()
    print(f'128 one-layer samples gave the zero vector; {recovered}/128 second-layer samples recovered a nonzero vector with {projective} distinct projective images')
