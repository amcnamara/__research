"""Recover every local matching by the cyclic gaps between its selected chords."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from check_trapped_matchings_at_the_coupled_marker import PORTS, CHORDS

N = 44
RING = tuple((i, (i + 1) % N) for i in range(N))
EDGE = RING + CHORDS


def interval(i, j):
    # Possible port choices and the uniquely forced internal rim edges
    # between fixed selected endpoints at i and j in cyclic order.
    end = j if j > i else j + N
    ports = sorted((p if p > i else p + N, t)
                   for t, p in enumerate(PORTS) if (p if p > i else p + N) < end)
    for bits in product((0, 1), repeat=len(ports)):
        seq = [i] + [x for (x, t), b in zip(ports, bits) if b] + [end]
        if all((y - x) % 2 for x, y in zip(seq, seq[1:])):
            ring = sum(1 << (t % N) for x, y in zip(seq, seq[1:]) for t in range(x + 1, y, 2))
            yield sum(1 << k for (_, k), b in zip(ports, bits) if b), ring


def generate():
    # No chord selected. If there is no exit either, both rim phases work.
    yield 0, sum(1 << i for i in range(0, N, 2))
    yield 0, sum(1 << i for i in range(1, N, 2))
    for j, p in enumerate(PORTS):
        for mask, r in interval(p, p):
            if not (mask & ((1 << j) - 1)):
                yield mask | (1 << j), r
    ends = set(range(N)) - set(PORTS)
    gaps = {(i, j): tuple(interval(i, j)) for i in ends for j in ends if i != j}
    bits = [(1 << a) | (1 << b) for a, b in CHORDS]
    selected = 0
    for t in range(1, 1 << len(CHORDS)):
        # Gray order visits each nonempty chord set exactly once.
        selected ^= bits[(t & -t).bit_length() - 1]
        rest = selected
        a = (rest & -rest).bit_length() - 1
        rest &= rest - 1
        prev = a
        choices = []
        while rest:
            b = (rest & -rest).bit_length() - 1
            allowed = gaps[prev, b]
            if not allowed:
                break
            choices.append(allowed)
            prev = b
            rest &= rest - 1
        else:
            choices.append(gaps[prev, a])
            for entries in product(*choices):
                yield sum(x for x, y in entries), ((t ^ (t >> 1)) << N) + sum(y for x, y in entries)


def complement(exitmask, matching):
    free = dict.fromkeys(range(N), 0)
    edges = set()
    for i, (u, v) in enumerate(EDGE):
        if not matching >> i & 1:
            edges.add((u, v))
            free[u] += 1
            free[v] += 1
    loose = {p for j, p in enumerate(PORTS) if not exitmask >> j & 1}
    assert all(d == 2 - (v in loose) for v, d in free.items())
    # Trace all open paths before paying for any internal cycle.
    graph = [set() for _ in range(N)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)

    def pull(start):
        v = start
        length = 0
        while graph[v]:
            w = graph[v].pop()
            graph[w].remove(v)
            v = w
            length += 1
        return v, length
    opened = []
    while loose:
        u = loose.pop()
        v, d = pull(u)
        loose.remove(v)
        opened.append((min(u, v), max(u, v), d))
    lengths = []
    for u in range(N):
        if graph[u]:
            v, d = pull(u)
            assert v == u
            lengths.append(d)
    assert sum(lengths) + sum(d for u, v, d in opened) == len(edges)
    return tuple(sorted(opened)), tuple(sorted(lengths))


def census():
    data = {}
    odd_on_open_only = 0
    for m, z in generate():
        assert (m, z) not in data
        path, cycles = complement(m, z)
        data[m, z] = sum(d % 2 for d in cycles)
        odd_on_open_only += int(data[m, z] == 0 and any(d % 2 for u, v, d in path))
    assert odd_on_open_only == 1763
    print("clean internally but with at least one odd open path", odd_on_open_only)
    assert set(m for m, z in data) == {m for m in range(64) if m.bit_count() % 2 == 0}
    assert Counter(data.values()) == {0: 2747, 1: 996, 2: 127, 3: 6}
    admissible = [(g, h) for (g, h), k in data.items() if k == 0]
    profiles = defaultdict(Counter)
    for (m, z), k in data.items():
        extra = whole = fixed = 0
        if k:
            extra = min((h & ~z).bit_count() for g, h in admissible)
            whole = min(2 * (z ^ h).bit_count() + (m ^ g).bit_count() for g, h in admissible)
            fixed = min((h & ~z).bit_count() for g, h in admissible if g == m)
            assert 4 * k <= 4 * extra <= whole <= 4 * fixed
        profiles[m][bool(k), k, extra, whole, fixed] += 1
    # Only now compare all rows with the signed parent census.
    from check_trapped_matchings_at_the_coupled_marker import EXPECTED
    assert [
        f"{component(profiles, m, 0)[1]}/{sum(profiles[m].values())}" for m in sorted(profiles)] == EXPECTED
    return profiles


def component(profiles, m, i):
    sums = Counter()
    for key, count in profiles[m].items():
        sums[int(key[i])] += count
    return sums


def mean(row):
    return F(sum(k * n for k, n in row.items()), sum(row.values()))


def check_price(profiles):
    limits = [F(21, 104), F(11, 52), F(67, 168), F(43, 21), F(131, 154)]
    attained = [12, 12, 20, 20, 17]
    # Units of the whole-edge cost are quarters of an edge.
    for i, (bound, mask) in enumerate(zip(limits, attained)):
        allrows = {m: component(profiles, m, i) for m in profiles}
        assert min((mean(row), m) for m, row in allrows.items()) == (bound, mask)
        print('index, mean minimum, mask, row', i, bound, mask, dict(sorted(allrows[mask].items())))
    for i, rate in [(2, F(39, 100)), (3, F(2)), (4, F(21, 25))]:
        z = F(255, 256)

        def tilt(m):
            row = component(profiles, m, i)
            return sum(z**k * v for k, v in row.items()) / sum(row.values())
        val, m = max((tilt(m), m) for m in profiles)
        assert val**rate.denominator < z**rate.numerator
        print('tilt winner, value, cost per block', m, val, rate)


def complete(profiles):
    """All legal joining masks on K7. The sixth edge at each of 0..5 is forced."""
    totals = {m: sum(row.values()) for m, row in profiles.items()}
    clean = {m: component(profiles, m, 0)[0] for m in profiles}
    steps = tuple((i, j) for i in range(6) for j in range(i + 1, 6))
    used = set()
    size = clear = 0
    avg = F(0)
    for choice in range(1 << 15):
        a = [0] * 7
        for k, (i, j) in enumerate(steps):
            if choice >> k & 1:
                a[i] |= 1 << (j - 1)
                a[j] |= 1 << i
        for i in range(6):
            if a[i].bit_count() % 2:
                a[i] |= 1 << 5
                a[6] |= 1 << i
        assert all(m in profiles for m in a)
        used.add(a[0])
        count = 1
        ok = 1
        for m in a:
            count *= totals[m]
            ok *= clean[m]
        size += count
        clear += ok
        avg += F(ok, count)
    assert (size, clear) == (22630335286458517056, 2617980816707444907)
    assert used == profiles.keys()
    avg /= 1 << 15
    assert F(clear, size) <= F(83, 104)**7 and F(clear, size) != avg
    print('whole, no interior odd cycle', size, clear)
    print('uniform full matching and uniform exterior probabilities', float(F(clear, size)), float(avg))


if __name__ == '__main__':
    rows = census()
    check_price(rows)
    complete(rows)
