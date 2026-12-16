"""Check the shared output prices, including depth and support on subsets.

The raw circuit pass fixes a choice at every OR before looking at the values.
A separate least-size search merges available names only when both the truth
table and the supported table agree. It has no depth limit.
"""

from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import combinations_with_replacement, permutations


def submasks(bits):
    a = bits
    while a:
        yield a
        a = (a - 1) & bits


def op(either, a, b):
    return a | b if either else a & b


def sources(n):
    """Constant zero, constant one, then each variable and its negation."""
    full = (1 << (1 << n)) - 1
    src = [0, full]
    for j in range(n):
        one = (full // ((1 << (1 << j)) + 1)) << (1 << j)
        src.extend([one, full ^ one])
    return tuple(src)


def switch_proofs(values, gates, output):
    """For each OR assignment find the actual set of reached names."""
    start = len(values) - len(gates)
    joins = [i for i, (either, _, _) in enumerate(gates, start) if either]
    found = set()
    for setting in range(1 << len(joins)):
        pick = {i: (setting >> j) & 1 for j, i in enumerate(joins)}
        used = {output}
        for i in range(len(values) - 1, start - 1, -1):
            if i not in used:
                continue
            either, a, b = gates[i - start]
            if either:
                used.add((a, b)[pick[i]])
            else:
                used.update((a, b))
        tables = frozenset(values[i] for i in used)
        true = values[output]
        for bits in tables:
            true &= bits
        if true:
            found.add((true, tables))
    return found


def supported(family, mask):
    accepted = 0
    for words, tests in family:
        if all(t & mask for t in tests):
            accepted |= words
    return accepted


def projection(src, gates):
    values, height = list(src), [0] * len(src)
    for either, a, b in gates:
        values.append(op(either, values[a], values[b]))
        height.append(1 + max(height[a], height[b]))
    return values, height


def trial(src, old, values, heights, yes_by_list, neg, checks, counts):
    """Use all paid names. Don't trim after rewriting or clone any survivors."""
    live = [bool(t & neg) for t in values]
    if not live[-1]:
        assert yes_by_list[neg] == 0
        return
    start = len(src)
    borders = [{i} if not live[i] else set() for i in range(start)]
    for i, (_, a, b) in enumerate(old, start):
        borders.append((borders[a] | borders[b]) if live[i] else {i})
    B = borders[-1]
    G = []
    aliases = list(range(start))
    removed = 0
    for i, (either, a, b) in enumerate(old, start):
        if live[i] and (a in B or b in B):
            assert either and live[a] != live[b]
            aliases.append(aliases[a if live[a] else b])
            removed += 1
        else:
            aliases.append(start + len(G))
            G.append((either, aliases[a], aliases[b]))
    assert removed >= len(B)
    q = aliases[-1]
    v, d = projection(src, G)
    other = switch_proofs(v, G, q)
    for h in checks:
        assert supported(other, h) == yes_by_list[h]
    assert v[q] == yes_by_list[neg]
    weight = sum(1 << heights[i] for i in B)
    assert weight + d[q] + 1 <= 1 << heights[-1]
    heap = [(d[aliases[i]], aliases[i]) for i in B]
    heapify(heap)
    while len(heap) > 1:
        _, a = heappop(heap)
        delay, b = heappop(heap)
        heappush(heap, (delay + 1, start + len(G)))
        G.append((True, a, b))
    f = heap[0][1] if heap else 0
    ftab, fd = projection(src, G)
    original = 0
    for i in B:
        original |= values[i]
    assert original == ftab[f]
    assert not (original & neg)
    assert not (values[-1] & ~v[q] & ~original)
    assert fd[f] <= max(0, weight - 1).bit_length()
    assert max(fd[f], fd[q]) <= heights[-1]
    if 0 < heights[-1] <= 3 and min(fd[f], fd[q]) >= heights[-1]:
        # Placement by smallest *actual* arrivals must already fit.
        raise AssertionError("both late too soon")
    assert sum(not e for e, _, _ in old) == sum(not e for e, _, _ in G)
    assert len(G) == len(old) - removed + max(0, len(B) - 1)
    counts["live"] += 1
    counts["empty"] += not B
    counts["drop"] += len(B)
    counts["cut"] += removed
    counts["changed"] += any(values[i] != v[aliases[i]] for i in B)
    return ftab[f], v[q], removed, len(B), len(G), fd[f], fd[q]


def all_networks():
    """Enumerate all output cones on two inputs through three gates.

    Pairs are unordered with repetitions. We allow different names with
    identical operations and identical inputs. Constants and all signs occur.
    """
    src = sources(2)
    start = len(src)
    subs = {i: [0, *submasks(i)] for i in range(1, 16)}
    counts = Counter()

    def grow(rows, open_gates):
        n = len(rows)
        size = start + n
        if n and len(open_gates) == 1:
            counts[n] += 1
            values, heights = projection(src, rows)
            proofs = switch_proofs(values, rows, size - 1)
            by_list = {j: supported(proofs, j) for j in range(16)}
            for neg, checks in subs.items():
                sig = [(t, t if t & neg else 0) for t in src]
                for e, a, b in rows:
                    sig.append(next_signature(e, sig[a], sig[b], neg))
                assert sig[-1] == (values[-1], by_list[neg])
                ans = trial(src, rows, values, heights, by_list, neg, checks, counts)
                if ans:
                    counts["lists"] += len(checks)
        if n == 3:
            return
        for a, b in combinations_with_replacement(range(size), 2):
            now = open_gates.difference((a, b)) | {size}
            if len(now) > 3 - n:
                continue
            for either in (False, True):
                grow(rows + [(either, a, b)], now)

    grow([], set())
    print("raw", dict(counts))
    assert [counts[i] for i in (1, 2, 3)] == [42, 588, 12936]
    assert counts["lists"] == 746336 and counts["changed"] == 52


def next_signature(either, a, b, neg):
    truth = op(either, a[0], b[0])
    return truth, op(either, a[1], b[1]) if truth & neg else 0


def minima(src, pos, neg):
    """One breadth-first state is the entire collection of available wires."""
    known = [t & (pos | neg) for t in src]
    start = frozenset((t, t if t & neg else 0) for t in known)
    targets = {(s, pos | t) for s in submasks(pos) for t in submasks(neg)}
    wrong, pair = {}, {}
    states = {start}
    gates = 0
    while states:
        for state in states:
            for value, sup in state:
                if not pos & ~value and value & neg:
                    for s in submasks(pos & ~sup):
                        wrong.setdefault((s, value), gates)
                if value & neg:
                    continue
                for q, _ in state:
                    if not pos & ~(value | q) and q & neg:
                        for s in submasks(pos & ~q):
                            pair.setdefault((s, value | q), gates)
        if len(wrong) == len(targets) == len(pair):
            break
        more = set()
        for state in states:
            for a, b in combinations_with_replacement(state, 2):
                for either in (True, False):
                    node = next_signature(either, a, b, neg)
                    if node not in state:
                        more.add(state | {node})
        states = more
        gates += 1
    assert set(wrong) == targets == set(pair)
    assert all(wrong[k] == 1 + pair[k] for k in targets)
    # Depth-only closure has no gate ceiling.
    d, level, first, lost = 0, start, {}, {}
    while True:
        for value, sup in level:
            first.setdefault(value, d)
            if not sup & pos and not pos & ~value:
                lost.setdefault(value, d)
        nxt = level | {
            next_signature(e, a, b, neg)
            for a, b in combinations_with_replacement(level, 2)
            for e in (False, True)
        }
        if nxt == level:
            break
        d, level = d + 1, nxt
    assert lost[pos] == first[pos] == min(lost.values())
    out = Counter()
    for t in submasks(neg):
        gap = lost[pos | t] - max(first[pos], first[t])
        assert gap in (0, 1)
        out[gap] += 1
    return len(targets), max(wrong.values()), out


def exhaustive_sizes():
    targets, peak, gaps, promises = 0, 0, Counter(), 0
    for p in range(1, 15):
        for n in submasks(15 ^ p):
            s, cost, gap = minima(sources(2), p, n)
            targets += s
            peak = max(peak, cost)
            gaps.update(gap)
            promises += 1
    print("minima", promises, targets, peak, dict(gaps))
    assert (promises, targets, peak, gaps) == (50, 194, 7, {1: 110})


def cube_orbit(neg):
    """Input permutations and sign flips preserve all three depth minima."""
    for order in permutations(range(3)):
        def perm(row):
            return sum(((row >> j) & 1) << i for i, j in enumerate(order))
        for flip in range(8):
            yield sum(1 << (flip ^ perm(i)) for i in range(8) if neg >> i & 1)


def depths(neg):
    """Full-cube signatures, with no gate limit. Annotate first depth."""
    first = {(t, t if t & neg else 0): 0 for t in sources(3)}
    fresh = list(first)
    depth = 0
    while fresh:
        depth += 1
        nxt = set()
        for a, h in fresh:
            for b, k in first:
                nxt.add((a | b, h | k))
                value = a & b
                nxt.add((value, h & k if value & neg else 0))
        fresh = nxt.difference(first)
        first.update(dict.fromkeys(fresh, depth))
    return first


def third_bit():
    remain = set(range(1, 255))
    gaps, controls = Counter(), {}
    forms, promises = 0, 0
    while remain:
        neg = min(remain)
        orbit = set(cube_orbit(neg))
        assert orbit <= remain
        remain -= orbit
        data = depths(neg)
        forms += 1
        for pos in submasks(255 ^ neg):
            promises += len(orbit)
            cost, ban = {}, {}
            for (val, signs), d in data.items():
                goal = val & (neg | pos)
                cost.setdefault(goal, d)
                if pos & val == pos and not signs & pos:
                    ban.setdefault(goal, d)
            assert min(ban.values()) == ban[pos] == cost[pos]
            for t in submasks(neg):
                same = ban[pos | t]
                gap = same - max(cost[pos], cost[t])
                assert gap in (0, 1)
                if same <= 3:
                    assert min(cost[pos], cost[t]) < same
                gaps[gap] += len(orbit)
                witness = ((pos | neg).bit_count(), pos, neg, t,
                           cost[pos], cost[t], same)
                controls[gap] = min(witness, controls.get(gap, witness))
    print("depths3", forms, promises, dict(gaps), controls)
    assert promises == 3**8 - 2 * 2**8 + 1
    assert sum(gaps.values()) == 4**8 - 2 * 3**8 + 2**8
    assert gaps == {0: 4784, 1: 47886} and controls[0][0] == 4


def inspect(src, rows, pos, neg, checks):
    assert not (pos & neg)
    values, heights = projection(src, rows)
    assert not pos & ~values[-1]
    proofs = switch_proofs(values, rows, len(values) - 1)
    by_list = {j: supported(proofs, j) for j in checks}
    assert not by_list[neg] & pos
    log = Counter()
    u, v, cuts, boundary, cost, a, b = trial(
        src, rows, values, heights, by_list, neg, checks, log
    )
    assert u & (pos | neg) == pos
    assert v & (pos | neg) == values[-1] & neg
    print("case", pos.bit_count(), neg.bit_count(), len(checks),
          "removed,marked", cuts, boundary,
          "old", len(rows), heights[-1], "new", cost, a, b,
          "changed", log["changed"])
    return u, v, log, (cost, a, b)


def named_cases():
    # Three bits in order of increasing significance. On rows 0 and 5
    # the function is true, on 1 and 2 false. The wrong table adds 2.
    src = sources(3)
    rows = [(False, 3, 5), (True, 4, 6), (True, 8, 9)]
    _, v, _, record = inspect(src, rows, 33, 6, range(0, 7, 2))
    assert record == (2, 2, 0) and v & 39 == 4

    # Reuse a dead signed product h inside another omitted name t.
    # The extra OR feeding t is reachable
    # only through t. Include a contradictory use and a shared subgate.
    src = sources(4)
    rows = [
        (False, 2, 5),   # 10 = h
        (False, 6, 9),   # 11 = z
        (True, 10, 11),  # 12 = h OR z
        (True, 10, 8),   # 13 = h OR w
        (False, 13, 10), # 14 = t
        (True, 14, 11),  # 15 = t OR z
        (False, 6, 7),   # 16 = 0
        (True, 12, 15),  # 17
        (True, 17, 16),  # 18
    ]
    pos = (1 << 1) | (1 << 9)
    neg = sum(1 << w for w in (0, 3, 4, 8, 14))
    _, _, log, _ = inspect(src, rows, pos, neg, [0, *submasks(neg)])
    assert log["changed"] and (log["cut"], log["drop"]) == (4, 3)


def first_both():
    """First depth in the infinite construction, full truth arrays."""
    n = 15
    src = sources(n)
    rows = []

    def add(either, a, b):
        rows.append((either, a, b))
        return len(src) + len(rows) - 1

    def fold(either, layer):
        while len(layer) > 1:
            layer = [add(either, l, r)
                     for l, r in zip(layer[::2], layer[1::2], strict=True)]
        return layer[0]

    x = [2 * i + 2 for i in range(9)]
    y = [2 * i + 2 for i in range(9, 14)]
    z = 30
    left = add(False, fold(False, y[1:]), add(True, y[0], add(True, *x[:2])))
    right = fold(True, [z, *x[2:]])
    add(True, left, right)
    pos = sum(1 << ((15 << 10) | raw) for raw in range(1, 512))
    singles = [1 << (v << 9) for v in range(64)]
    neg = sum(singles)
    checks = {0, neg} | {a | b for a, b in combinations_with_replacement(singles, 2)}
    u, v, _, record = inspect(src, rows, pos, neg, checks)
    assert record == (13, 4, 4)
    # Single-coordinate obstructions at two distinct base inputs.
    x_base = 15 << 10
    y_base = 31 << 9
    assert not (u >> x_base & 1) and v >> y_base & 1 and v >> (1 << 14) & 1
    assert all(u >> (x_base ^ (1 << j)) & 1 for j in range(9))
    assert not any(v >> (y_base ^ (1 << j)) & 1 for j in range(9, 14))


if __name__ == "__main__":
    all_networks()
    exhaustive_sizes()
    third_bit()
    named_cases()
    first_both()
