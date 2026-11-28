"""Check the partition charge, native local descent, and finite holonomy balls."""

from itertools import product
from random import Random


def bad(row, word):
    sites, neg = row
    return (word ^ neg) & sites in (0, sites)


def charge_controls():
    cases = 0
    maxima = {}
    for blocks in ((1, 6), (2, 5), (4, 3), (1, 2, 4)):
        observed = []
        for x, y, neg in product(range(8), repeat=3):
            row = (7, neg)
            summed = 0
            for mask in blocks:
                replacement = (x & ~mask) | (y & mask)
                summed += bad(row, replacement) + bad(row, replacement ^ mask)
            twice = summed - 2 * (len(blocks) - 1) * bad(row, x)
            bound = 2 if len(blocks) == 2 else 1
            assert twice <= bound
            observed.append(twice)
            cases += 1
        maxima[len(blocks)] = max(observed)
    assert maxima == {2: 2, 3: 1}
    return cases


def connected(mask, adjacency):
    seen = mask & -mask
    while True:
        expansion = seen
        for i, neighbors in enumerate(adjacency):
            if seen >> i & 1:
                expansion |= neighbors & mask
        if expansion == seen:
            return seen == mask
        seen = expansion


def packing_controls():
    rng = Random(123745)
    certs = 0
    strict_steps = 0
    for n in range(4, 9):
        for trial in range(20):
            k = trial % 3 + 1
            rows, adjacency = [], [0] * n
            for _ in range(3*n):
                triple = rng.sample(range(n), 3)
                sites = sum(1 << i for i in triple)
                rows.append((sites, rng.getrandbits(n) & sites))
                for i in triple:
                    adjacency[i] |= sites ^ (1 << i)
            loss = [sum(bad(row, x) for row in rows) for x in range(1 << n)]
            moves = [s for s in range(1, 1 << n) if s.bit_count() <= k and connected(s, adjacency)]
            x = rng.randrange(1 << n)
            while True:
                updated = next((x ^ s for s in moves if loss[x ^ s] < loss[x]), x)
                if updated == x:
                    break
                strict_steps += 1
                x = updated
            assert all(loss[x ^ s] >= loss[x] for s in range(1 << n) if s.bit_count() <= k)
            for _ in range(12):
                order = rng.sample(range(n), n)
                blocks = [sum(1 << i for i in order[j:j+k]) for j in range(0, n, k)]
                internal = 0
                for block in blocks:
                    local = [row for row in rows if not row[0] & ~block]
                    internal += min(sum(bad(row, y) for row in local)
                                    for y in range(1 << n) if not y & ~block)
                spans = [sum(bool(row[0] & block) for block in blocks) for row in rows]
                assert 2 * loss[x] <= 2 * internal + 2 * spans.count(2) + spans.count(3)
                certs += 1
    return certs, strict_steps


def heisenberg_controls():
    # Right multiplication on the unitriangular 3-by-3 matrices modulo p.
    p = 7
    reached = {(0, 0, 0)}
    for r in range(1, 13):
        layer = set(reached)
        for a, b, c in reached:
            for d in (1, -1):
                layer.add(((a + d) % p, b, c))
                layer.add((a, (b + d) % p, (c + a*d) % p))
        reached = layer
        assert len(reached) <= (2*r+1)**2 * (2*r*r+1)
        # A word of length r has bounded horizontal displacement and central
        # area. Check each endpoint belongs to the stated collected box.
        horiz = {v % p for v in range(-r, r + 1)}
        center = {v % p for v in range(-r*r, r*r + 1)}
        assert all(a in horiz and b in horiz and (c - a*b) % p in center for a, b, c in reached)
    assert len(reached) == p**3
    return len(reached)


if __name__ == "__main__":
    print(f"{charge_controls()} signed crossing-clause comparisons attain both charge bounds.")
    cases, steps = packing_controls()
    print(f"{cases} partition bounds after {steps} improving connected moves on 100 native instances.")
    print(f"Central-coordinate growth controls cover all {heisenberg_controls()} Heisenberg sheets.")
