"""Raw local tests, grid-boundary charges and a projected two-by-two barrier."""

from heapq import heappop, heappush
from itertools import product


def cell_defects(ports, rim):
    """Four degree tests, one even face test, and the exclusion of internal edge 0."""
    degrees = [((ports >> i) & 1) + ((rim >> i) & 1) + ((rim >> ((i-1) % 4)) & 1)
               for i in range(4)]
    return sum(d != 1 for d in degrees), rim.bit_count() % 2, rim & 1


def port_tables():
    floors = []
    for ports in range(16):
        actual = [cell_defects(ports, rim) for rim in range(16)]
        physical = [sum(d) for d in actual]
        assert sum(v == 0 for v in physical) == int(ports in (0, 15))
        # Also permit the edge exclusion to be eliminated up front.
        assert sum(physical[rim] == 0 for rim in range(0, 16, 2)) == int(ports in (0, 15))
        assert sum(not (deg or odd) for deg, odd, _ in actual) == {0: 2, 15: 1}.get(ports, 0)
        floors.append(min(physical))
    assert floors == [0] + [1]*11 + [2, 1, 1, 0]
    return floors


def boundary_cap():
    """K4 without uv. Attach the ports at u,v, forbid internal edge uw."""
    allowed = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    counts = []
    for p, q in product(range(2), repeat=2):
        total = 0
        for mask in range(1 << len(allowed)):
            degree = [p, q, 0, 0]
            for i, (v, w) in enumerate(allowed):
                if mask >> i & 1:
                    degree[v] += 1
                    degree[w] += 1
            total += mask & 1 == 0 and all(d == 1 for d in degree)
        counts.append(total)
    assert counts == [1, 0, 0, 1]
    return counts


def grid(r):
    """Number every physical exterior link once, including all exposed boundary ports."""
    keys = {}
    ports = []
    adjacent = []
    for i, j in product(range(r), repeat=2):
        labels = []
        for di, dj in [(-1, 0), (0, 1), (1, 0), (0, -1)]:
            other = (i+di, j+dj)
            link = tuple(sorted(((i, j), other)))
            labels.append(keys.setdefault(link, len(keys)))
            if 0 <= other[0] < r and 0 <= other[1] < r and (di > 0 or dj > 0):
                adjacent.append((r*i+j, r*other[0]+other[1]))
        ports.append(labels)
    return ports, adjacent, len(keys)


def boundary_profile(r):
    _, adjacent, _ = grid(r)
    n = r*r
    best = [len(adjacent)+1]*(n+1)
    for mask in range(1 << n):
        size = mask.bit_count()
        boundary = sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in adjacent)
        best[size] = min(best[size], boundary)
    assert best == best[::-1] and best[0] == 0
    mid = best[n//2]
    assert mid == {1: 0, 2: 2, 3: 4, 4: 4}[r]
    return mid, best[max(0, n//2-1):min(n+1, (n+1)//2+2)]


def adjacent_raw_controls():
    count = 0
    for left, right in product(range(16), repeat=2):
        # Right port of the first cell equals left port of the second.
        if ((left >> 1) ^ (right >> 3)) & 1:
            continue
        for a, b in product(range(16), repeat=2):
            bad = sum(cell_defects(left, a)) + sum(cell_defects(right, b))
            if (left & 1) != (right & 1):
                assert bad
            count += 1
    return count


def projected_barrier(floor):
    ports, adjacent, bits = grid(2)
    assert bits == 12
    costs = []
    for word in range(1 << bits):
        rows = [sum(((word >> link) & 1) << j for j, link in enumerate(cell)) for cell in ports]
        phase = [p & 1 for p in rows]
        majority = [int(p.bit_count() > 2 or (p.bit_count() == 2 and (p & 1))) for p in rows]
        invalid = [p not in (0, 15) for p in rows]
        for a, b in adjacent:
            assert phase[a] == phase[b] or invalid[a] or invalid[b]
        broken = sum(majority[a] != majority[b] for a, b in adjacent)
        minority = sum(min(p.bit_count(), 4-p.bit_count()) for p in rows)
        assert broken <= minority <= 2*sum(invalid)
        cost = sum(floor[p] for p in rows)
        assert sum(invalid) <= cost
        costs.append(cost)
    # Single link flips with independent optimal internal fillings at every step.
    dist = {0: 0}
    todo = [(0, 0)]
    target = (1 << bits)-1
    while todo:
        barrier, at = heappop(todo)
        if dist[at] != barrier:
            continue
        if at == target:
            assert barrier == 2
            return len(costs), barrier
        for j in range(bits):
            nxt = at ^ (1 << j)
            candidate = max(barrier, costs[nxt])
            if candidate < dist.get(nxt, candidate+1):
                dist[nxt] = candidate
                heappush(todo, (candidate, nxt))
    raise AssertionError("Disconnected free-link hypercube")


def physical_barrier():
    """Enumerate the low-energy shells of the full 28-bit free grid, retaining every rim."""
    ports, _, bits = grid(2)
    options = [sorted((sum(cell_defects(p, r)), r) for r in range(16)) for p in range(16)]
    for ceiling in (2, 3, 4):
        allowed = set()
        for exterior in range(1 << bits):
            rows = [sum(((exterior >> link) & 1) << j for j, link in enumerate(cell)) for cell in ports]
            if sum(options[p][0][0] for p in rows) > ceiling:
                continue
            def append(i, word, left):
                if i == len(rows):
                    allowed.add(word)
                    return
                for cost, rim in options[rows[i]]:
                    if cost > left:
                        break
                    append(i+1, word | (rim << (bits+4*i)), left-cost)
            append(0, exterior, ceiling)
        start = sum(options[0][0][1] << (bits+4*i) for i in range(len(ports)))
        target = (1 << bits)-1
        assert start in allowed and target in allowed
        reachable = {start}
        work = [start]
        while work:
            word = work.pop()
            for j in range(bits+4*len(ports)):
                other = word ^ (1 << j)
                if other in allowed and other not in reachable:
                    work.append(other)
                    reachable.add(other)
        if target in reachable:
            assert (ceiling, len(allowed), len(reachable)) == (3, 4925, 4343)
            return ceiling, len(allowed), len(reachable)
    raise AssertionError("The checked physical shell misses every path")


if __name__ == "__main__":
    floors = port_tables()
    print("square minimum raw violations at masks 0..15", floors)
    print("pinned K4-minus-edge boundary fillings", boundary_cap())
    print("raw adjacent two-cell assignments", adjacent_raw_controls())
    for r in range(1, 5):
        print("side, minimum balanced cut, near-balanced cut profile", r, *boundary_profile(r))
    print("free 2x2 exterior words, projected one-link minimax", *projected_barrier(floors))
    print("full 2x2 one-bit minimax, raw shell size, ground component size", *physical_barrier())
