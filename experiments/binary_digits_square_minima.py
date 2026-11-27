"""Exact small controls for low binary digits of minimum square-truncation lifts."""

from collections import Counter, deque
from fractions import Fraction
from itertools import product
from random import Random

from uniform_star_square_noise import Braid


def series_product(left, right, cap):
    out = [0] * (cap+1)
    for i, x in enumerate(left):
        if x:
            for j, y in enumerate(right[:cap-i+1]):
                out[i+j] += x*y
    return out


def divided_by_unit(num, den):
    assert den[0] == 1
    out = []
    for n, value in enumerate(num):
        out.append(value - sum(den[j]*out[n-j] for j in range(1, n+1)))
    return out


def subset_partition(sites, degrees, field, multiplicity, y, cap):
    def odds(i, active, shifts, prec):
        d = degrees[i]
        if d > prec:
            return [0] * (prec+1)
        limit = prec-d
        val = [1] + [0]*limit
        remaining = [v for v in active if v != i]
        child_fields = shifts.copy()
        for j in remaining:
            m = multiplicity.get(tuple(sorted((i, j))), 0)
            if m:
                child = odds(j, remaining, child_fields, limit)
                den = child.copy()
                den[0] += 1
                num = [w * y**(-2*m) for w in child]
                num[0] += 1
                val = series_product(val, divided_by_unit(num, den), limit)
                child_fields[j] -= 2*m
        return [0]*d + [w * y**shifts[i] for w in val]

    total = [1] + [0]*cap
    for at, i in enumerate(sites):
        part = odds(i, sites[at:], field, cap)
        part[0] += 1
        total = series_product(total, part, cap)
    return total


def scores(events, word):
    pairs = [(word[i]^s, word[j]^t) for i, s, j, t in events]
    return sum(2-x-y for x, y in pairs), sum(x != y for x, y in pairs)


def residue(sites, events, hstar, k, pin=None):
    cap = 2*k-2
    if hstar >= k:
        return 0
    offsets = [[] for _ in range(sites)]
    for i, s, j, t in events:
        offsets[i].append(s)
        offsets[j].append(t)
    both = [i for i, signs in enumerate(offsets) if len(set(signs)) == 2]
    if len(both) > cap:
        return 0
    pinned = pin.copy() if isinstance(pin, dict) else dict([pin] if pin is not None else [])
    mixed = [i for i in both if i not in pinned]
    free = [i for i, signs in enumerate(offsets) if signs and i not in both and i not in pinned]
    idle = sum(not signs and i not in pinned for i, signs in enumerate(offsets))
    degrees = [len(s) for s in offsets]
    multiple = Counter(tuple(sorted((i, j))) for i, _, j, _ in events if i != j)
    y = Fraction(1 << (sites+1))
    coeffs = [0]*(cap+1)
    for values in product(range(2), repeat=len(mixed)):
        word = [1^signs[0] if signs else 0 for signs in offsets]
        for i, bit in [*pinned.items(), *zip(mixed, values)]:
            word[i] = bit
        a, h = scores(events, word)
        if a > cap:
            continue
        differences = {}
        for i in free:
            word[i] ^= 1
            differences[i] = scores(events, word)[1]-h
            word[i] ^= 1
        block = subset_partition(free, degrees, differences, multiple, y, cap-a)
        for j, weight in enumerate(block):
            coeffs[a+j] += (1 << idle) * y**h * weight
    assert all(int(c) == c for c in coeffs)
    packed = int(y)
    return sum((int(c) // packed**hstar % packed) << ((a+hstar)//2)
               for a, c in enumerate(coeffs) if (a+hstar) % 2 == 0) % (1 << k)


def cut_labels(n, edges, pins):
    source, sink = n, n+1
    capacity = [Counter() for _ in range(n+2)]
    for i, j in edges:
        if i != j:
            capacity[i][j] += 1
            capacity[j][i] += 1
    for v, bit in pins.items():
        if bit:
            capacity[v][sink] = 1+len(edges)
        else:
            capacity[source][v] = 1+len(edges)
    while True:
        prev = {source: None}
        queue = deque([source])
        while queue and sink not in prev:
            v = queue.popleft()
            for w, room in capacity[v].items():
                if room and w not in prev:
                    prev[w] = v
                    queue.append(w)
        if sink not in prev:
            return [int(i not in prev) for i in range(n)]
        v = sink
        while prev[v] is not None:
            w = prev[v]
            capacity[w][v] -= 1
            capacity[v][w] += 1
            v = w


def minimum_below(n, events, k):
    current = [0]*n
    best = 0
    for last in range(len(events)):
        special = []
        ordinary = []
        for order, (i, s, j, t) in enumerate(events[:last+1]):
            if order == last or current[i]^s^current[j]^t:
                special.append((i, s, j, t))
            else:
                ordinary.append((i, j))
        endpoints = sorted({v for i, _, j, _ in special for v in (i, j)})
        best = k
        winner = None
        for values in product(range(2), repeat=len(endpoints)):
            pins = dict(zip(endpoints, values))  # in the gauge of the previous word
            gauge = cut_labels(n, ordinary, pins)
            candidate = [x^g for x, g in zip(current, gauge)]
            cost = scores(events[:last+1], candidate)[1]
            if cost < best:
                best, winner = cost, candidate
        if winner is None:
            return k
        current = winner
    return best


def physical_braid():
    braid = Braid(4)
    braid.field(0, 1, 2)
    braid.field(0, 1, 2)
    # Two identical-program events expose an asymmetric marked count.
    braid.event(0, 3, 1)
    braid.event(0, 3, 1)
    offsets = [0]*4
    events = []
    for i, j, face in braid.events:
        if not face:
            events.append((i, offsets[i], j, offsets[j]))
        offsets[i] ^= face
        offsets[j] ^= face
    assert offsets == [0]*4
    rim_options = {}
    marked_rims = {}
    observed = next(at for at, (_, _, face) in enumerate(braid.events) if face == 0)
    for face, x, y in product(range(2), repeat=3):
        ports = [x, y, x^face, y^face]
        weights = [sum(rim) for rim in product(range(2), repeat=4)
                   if sum(rim) % 2 == face and
                   all((ports[v]^rim[v]^rim[v-1]) == 1 for v in range(4))]
        rim_options[face, x, y] = min(weights), weights.count(min(weights))
        marked_rims[face, x, y] = sum(1 for rim in product(range(2), repeat=4)
            if sum(rim) == min(weights) and sum(rim) % 2 == face and rim[0] == 1
            and all((ports[v]^rim[v]^rim[v-1]) == 1 for v in range(4)))
    by_weight = Counter()
    by_rim = Counter()
    for word in product(range(2), repeat=4):
        bits = list(word)
        cost, count, marked_count = 0, 1, 1
        for at, (i, j, face) in enumerate(braid.events):
            low, times = rim_options[face, bits[i], bits[j]]
            cost += bits[i] + bits[j] + low
            count *= times
            marked_count *= marked_rims[face, bits[i], bits[j]] if at == observed else times
            bits[i] ^= face
            bits[j] ^= face
        by_weight[cost, word[0]] += count
        by_rim[cost] += marked_count
    floor = min(w for w, _ in by_weight)
    hstar = floor-2*len(braid.events)
    exact = [by_weight[floor, bit] for bit in (0, 1)]
    for k in range(1, 11):
        assert minimum_below(4, events, k) == min(k, hstar)
        for bit in (0, 1):
            assert residue(4, events, hstar, k, (0, bit)) == exact[bit] % (1 << k)
        assert residue(4, events, hstar, k) == sum(exact) % (1 << k)
        i, si, j, sj = events[0]
        marked = 0
        for a, b in product(range(2), repeat=2):
            if marked_rims[0, a, b]:
                shift = int(rim_options[0, a, b][1] == 2)
                raw = residue(4, events, hstar, k+shift, {i: a^si, j: b^sj})
                assert raw % (1 << shift) == 0
                marked += raw >> shift
        assert marked % (1 << k) == by_rim[floor] % (1 << k)
    return len(braid.events), hstar, exact, by_rim[floor]


def signed_controls():
    rng = Random(588)
    trials = 0
    for case in range(32):
        n = 3 + case % 4
        events = [(rng.randrange(n), rng.randrange(2), rng.randrange(n), rng.randrange(2))
                  for _ in range(1+case % 9)]
        table = [(word, *scores(events, word)) for word in product(range(2), repeat=n)]
        best = min(h for _, _, h in table)
        for k in (1, 2, 4, 6):
            assert minimum_below(n, events, k) == min(k, best)
            for pin in [None, (0, 0), (0, 1)]:
                exact = sum(1 << ((a+h)//2) for word, a, h in table
                            if h == best and (pin is None or word[pin[0]] == pin[1]))
                assert residue(n, events, best, k, pin) == exact % (1 << k)
                trials += 1
    # The baseline is the unique all-one assignment with one minimum lift.
    # The all-zero assignment ties in energy but contributes 2^30 other physical lifts.
    star = [(0, 0, j, 0) for j in range(1, 31)]
    assert residue(31, star, 0, 5) == 1
    return trials


if __name__ == "__main__":
    print("physical squares, minimum discordance, exterior counts and marked rim count", physical_braid())
    print("signed event/pin/modulus controls", signed_controls())
