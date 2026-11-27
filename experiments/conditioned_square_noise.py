"""Independent parity elimination and exact likelihood controls for a square truncation."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod


def squares_on_strands(count, rewards):
    """Return the ordered wire names at each crossing and its optional favored row."""
    remaining = {pair: rows[:] for pair, rows in rewards.items()}
    passes = max(2, max((len(rows) + len(rows) % 2 for rows in remaining.values()), default=0))
    order = list(range(count))
    squares = []
    for _ in range(passes):
        for stop in reversed(range(1, count)):
            for i in range(stop):
                upper, lower = order[i:i + 2]
                key = tuple(sorted((upper, lower)))
                rows = remaining.get(key)
                row = rows.pop() if rows else None
                if row is not None and upper != key[0]:
                    row = row[::-1]
                squares.append(((upper, lower), row))
                order[i:i + 2] = [lower, upper]
    assert order == list(range(count))
    assert not any(remaining.values())
    return squares


def physical_instance(count, rewards, balanced=True):
    cells = squares_on_strands(count, rewards)
    num = len(cells)
    visits = [[] for _ in range(count)]
    for cell, (pair, _) in enumerate(cells):
        for side, wire in enumerate(pair):
            visits[wire].append((cell, side))
    edges = [(4 * s + i, 4 * s + (i + 1) % 4) for s in range(num) for i in range(4)]
    offset = {}
    query = None
    for wire, steps in enumerate(visits):
        assert len(steps) % 2 == 0
        for j, (s, side) in enumerate(steps):
            t, dest = steps[(j + 1) % len(steps)]
            port, next_port = 4 * s + side + 2, 4 * t + dest
            value = int(j >= len(steps) // 2) if balanced else int(j % 3 == 2)
            offset[port] = offset[next_port] = (wire, value)
            if wire == 0 and j == 0:
                query = len(edges)
            edges.append((port, next_port))
    checks = []
    for s, (_, favored) in enumerate(cells):
        h = int(favored is None)
        check = sum(1 << (4 * s + i) for i in range(4))
        checks.append((check, h))
        for i in range(4):
            port = 4 * s + i
            if favored is not None:
                star = favored[i % 2] ^ offset[port][1]
            elif i < 2:
                star = (s + i) % 2
            else:
                star = (s + i - 2) % 2 ^ 1 ^ offset[port - 2][1] ^ offset[port][1]
            incident = (j for j, endpoints in enumerate(edges) if port in endpoints)
            checks.append((sum(1 << j for j in incident), star))
    return cells, edges, checks, offset, query


def syndrome_words(checks, width):
    """Solve the actual edge parity rows by elimination without using strand labels."""
    pivots = {}
    for mask, rhs in checks:
        while mask:
            i = mask.bit_length() - 1
            if i not in pivots:
                pivots[i] = (mask ^ (1 << i), rhs)
                break
            old, value = pivots[i]
            mask ^= old ^ (1 << i)
            rhs ^= value
        else:
            if rhs:
                return
    free = sorted(set(range(width)) - pivots.keys())
    for values in product(range(2), repeat=len(free)):
        word = sum(value << i for i, value in zip(free, values))
        for i, (mask, value) in sorted(pivots.items()):
            word |= (value ^ ((word & mask).bit_count() % 2)) << i
        yield word


def physical_control(balanced):
    rewards = {(0, 1): [(1, 1), (0, 1)], (1, 2): [(0, 0)], (0, 2): [(1, 1)]}
    cells, edges, checks, offsets, query = physical_instance(3, rewards, balanced)
    adjacency = defaultdict(set)
    for a, b in edges:
        assert a != b and b not in adjacency[a]
        adjacency[a].add(b)
        adjacency[b].add(a)
    assert set(map(len, adjacency.values())) == {3}
    for removed in combinations(adjacency, 2):
        allowed = set(adjacency).difference(removed)
        seen = {min(allowed)}
        stack = list(seen)
        while stack:
            neighbors = adjacency[stack.pop()] & (allowed - seen)
            stack.extend(neighbors)
            seen.update(neighbors)
        assert seen == allowed
    num = len(cells)
    logical = defaultdict(Counter)
    for word in syndrome_words(checks, len(edges)):
        wires = [None] * 3
        for j in range(4 * num, len(edges)):
            wire, offset = offsets[edges[j][0]]
            value = offset ^ ((word >> j) & 1)
            assert wires[wire] in (None, value)
            wires[wire] = value
        assert wires[0] == (word >> query) & 1
        logical[tuple(wires)][word.bit_count()] += 1
    assert len(logical) == 8
    for z, counts in logical.items():
        hits = sum(tuple(z[i] for i in pair) == target for pair, target in cells if target is not None)
        external = sum(z[wire] ^ offset for a, _ in edges[4 * num:] for wire, offset in [offsets[a]])
        odd = sum(row is None for _, row in cells)
        assert min(counts) == external + odd + 2 * (num - odd - hits)
        for rho in (Fraction(1, 2), Fraction(7, 8), Fraction(1), Fraction(3, 2)):
            rim = (rho + rho**3)**odd * (1 + rho**4)**hits * (2*rho**2)**(num-odd-hits)
            assert sum(n * rho**w for w, n in counts.items()) == rho**external * rim
    return len(edges), sum(sum(counts.values()) for counts in logical.values())


def guarded_control(satisfiable, q=3):
    # Specialized input F(x)=x or F(x)=false, with t at index 0 and x at 1.
    # H=(1-t)(x+sum(y))+t(1-x) on YES and omit the last -tx on NO.
    d = q + 3
    spare = d - 1
    terms = [((0, 1), (1, 1), int(satisfiable))]
    for i in range(1, q + 2):
        terms.append(((0, i), (1, 1), 1))
        terms.extend(((i, spare), (1, j), -1) for j in range(2))
    terms.extend(((0, spare), (1, j), -1) for j in range(2))
    rewards = defaultdict(list)
    constant = 0
    for pair, row, coefficient in terms:
        if coefficient < 0:
            rewards[pair].extend(p for p in product(range(2), repeat=2) if p != row)
            constant += coefficient
        else:
            rewards[pair].extend([row] * coefficient)
    R = d + q + 4
    repeated = {pair: R * rows for pair, rows in rewards.items()}
    squares = squares_on_strands(d, repeated)
    weights = Counter()
    grounds = Counter()
    K = Fraction(17, 8)
    for z in product(range(2), repeat=d):
        hits = sum(tuple(z[i] for i in pair) == row for pair, row in squares if row is not None)
        energy = (1-z[0]) * sum(z[1:-1]) + z[0]*(1-int(satisfiable)*z[1])
        assert hits + R * constant == -R * energy
        grounds[z[0]] += int(energy == 0)
        weights[z[0]] += K**(-R*energy)
    assert grounds[0] == 2 and grounds[1] == 2 * 2**q * int(satisfiable)
    marginal = weights[1] / sum(weights.values())
    assert abs(marginal - Fraction(grounds[1], sum(grounds.values()))) < Fraction(1, 2**(q+4))
    return len(squares), float(marginal)


def main():
    for a, b, c in product(range(2), repeat=3):
        penalty = a*b - 2*a*c - 2*b*c + 3*c
        assert penalty >= 0 and (penalty == 0) == (c == a*b)
    for a, c in product(range(2), repeat=2):
        assert ((a+c-1)**2 == 0) == (c == 1-a)
    count = 0
    for x in product(range(2), repeat=4):
        for s in product(range(2), repeat=4):
            for h in range(2):
                rows = [sum(r) for r in product(range(2), repeat=4)
                        if sum(r) % 2 == h and all(r[i-1] ^ r[i] ^ x[i] == s[i] for i in range(4))]
                b = tuple(i ^ j for i, j in zip(x, s))
                expected = []
                if b[0] ^ b[2] == b[1] ^ b[3] == h:
                    expected = [1, 3] if h else ([0, 4] if not any(b) else [2, 2])
                assert sorted(rows) == expected
                count += 1
    print("local syndrome and boundary tables", count)
    print("physical edges and independently enumerated words", physical_control(True), physical_control(False))
    print("guarded squares and exact posterior converted to float", guarded_control(False), guarded_control(True))


if __name__ == "__main__":
    main()
