"""Layer flattening, marked pin transfers, and the crossing of the marked count."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from interior_selector_marginal import bridge, mul, power, private, trace_chain
from signed_expander_passive_escape import regular_double
from three_rates_in_a_physical_xor_block import marker_bounds


def physical_pin_control():
    checked = 0
    for spacer in (1, 2, 5):
        marker_bounds(spacer)
        letters = [mul(private(c), bridge(spacer)) for c in (0, 1)]
        for buffer in (1, 2, 4):
            pad = power(letters[1], buffer)
            for phase in (0, 1):
                probe = mul(private(phase, probe=True), bridge(spacer, demand=1))

                def ring(left, right):
                    # The left pin has an adjacent pair, the right pin two singles.
                    a, b = int(phase or not left), int(phase or not right)
                    return trace_chain([pad, power(letters[a], 2), pad,
                                        letters[b], pad, letters[b], pad, probe])

                if phase:
                    assert ring(1, 0) == ring(0, 1)
                else:
                    assert ring(1, 0) > ring(0, 1)
                checked += 1
    return checked


def orientation_control():
    checks = 0
    for size in (2, 4, 6, 8, 10, 12, 14):
        half = size // 2
        mask = (1 << half) - 1
        tables = defaultdict(Counter)
        for word in range(1 << size):
            marked, unmarked = word & mask, word >> half
            u = (marked ^ unmarked).bit_count()
            tables[word.bit_count(), u][marked.bit_count()] += 1
        for (j, u), tally in tables.items():
            both = (j-u)//2
            type_count = comb(half, u) * comb(half-u, both)
            assert tally == {both+i: type_count*comb(u, i) for i in range(u+1)}
            for kappa in (F(1), F(4, 3), F(7, 5)):
                total = sum(count*kappa**m for m, count in tally.items())
                assert total == type_count * kappa**both * (1+kappa)**u
                marked_mean = sum(m*count*kappa**m for m, count in tally.items()) / total
                assert marked_mean - F(j, 2) == u * (kappa-1)/(2*(kappa+1))
                checks += 1
    return checks


def scalar_cells():
    n, edges = regular_double(2)
    h = n // 2
    layer_mask = (1 << h) - 1
    masks = [sum(1 << x for x in mark) for mark in combinations(range(h), h//2)]
    marks = [a | (b << h) for a, b in product(masks, repeat=2)]
    penalty, kappa = F(1, 4), F(3, 2)
    active_penalty = 2*penalty/(1+penalty**2)
    words = defaultdict(list)
    active_sum, passive_sum = Counter(), Counter()
    active, passive = {}, {}
    for word in range(1 << n):
        left, right = (word & layer_mask).bit_count(), (word >> h).bit_count()
        cost = sum(((word >> a) ^ (word >> b)) & 1 == 0 for a, b in edges)
        assert cost >= 9*abs(h-left-right)
        if right == 0:
            assert cost == 9*(h-left)
        c = (left, right)
        words[c].append(word)
        active[word] = 2**(10*n) * active_penalty**cost
        passive[word] = (1+penalty)**(10*n)*penalty**(left+right)*kappa**((word & marks[0]).bit_count())
        active_sum[c] += active[word]
        passive_sum[c] += passive[word]
    checks = 0
    for cell, bucket in words.items():
        mixed = Counter()
        for word in bucket:
            hist = Counter((word & mark).bit_count() for mark in marks)
            if word == bucket[0]:
                baseline = hist
            assert hist == baseline
            for m, count in hist.items():
                mixed[m] += active[word] * count
        assert all(mixed[m] == active_sum[cell]*count for m, count in baseline.items())
        checks += len(bucket)*len(marks)
    total = sum(active_sum.values()) + sum(passive_sum.values())
    moment = 0
    for c, bucket in words.items():
        cell_sum = active_sum[c] + passive_sum[c]
        nu = [(active[w] + passive[w]) / ((h+1)**2*cell_sum) for w in bucket]
        assert sum(nu) == F(1, (h+1)**2)
        moment += sum(((active[w] + passive[w])/total)**2 / q for w, q in zip(bucket, nu))
    assert moment == (h+1)**2 * sum(((active_sum[c]+passive_sum[c])/total)**2 for c in words)
    assert moment <= (h+1)**2
    return len(words), checks


def unmarked_strip():
    checks = 0
    for h in range(2, 21):
        # Reflect an attempted move out of [0,h]. Each adjacent atom has the
        # same two directed stationary flows under the uniform level laws.
        hitting = [h*(h+1) - j*(j+1) for j in range(h+1)]
        for j in range(h):
            up = F(1, 2*comb(h, j)*(h-j))
            down = F(1, 2*comb(h, j+1)*(j+1))
            assert up == down
            assert hitting[j] == 1 + F(hitting[max(0, j-1)] + hitting[j+1], 2)
            checks += 1
        assert hitting[-1] == 0
    return checks


def count_crossing(capacity):
    # State is the four counts of marked/unmarked ones in the left/right layer.
    # With doubled excess the levels 1 and 2 give an exact finite crossing test.
    h = 2 * capacity
    boundary = max(2, capacity//3)
    def classify(state):
        lm, lu, rm, ru = state
        l, r = lm+lu, rm+ru
        b = min(l, h-l) + min(r, h-r)
        excess = lm-lu+rm-ru
        same = (2*l < h) == (2*r < h)
        return b, excess, same

    def removed(state):
        b, excess, same = classify(state)
        return ((b >= boundary and 1 <= excess <= 2)
                or (b == boundary and same and excess <= 2)
                or (b == boundary and not same and excess >= 1))

    start = (0, 0, 0, 0)
    visited = {start}
    work = deque([start])
    while work:
        state = work.popleft()
        b, excess, same = classify(state)
        assert (b < boundary and same) or (b >= boundary and excess > 2)
        for i, val in enumerate(state):
            for step in (-1, 1):
                if 0 <= val+step <= capacity:
                    child = state[:i] + (val+step,) + state[i+1:]
                    if child not in visited and not removed(child):
                        visited.add(child)
                        work.append(child)
    return len(visited), (capacity+1)**4


if __name__ == "__main__":
    print(f"Literal marked pin and probe comparisons: {physical_pin_control()}")
    print(f"Conditional marked orientation identities: {orientation_control()}")
    print(f"Layer cells and word/mark checks: {scalar_cells()}")
    print(f"Unmarked strip detailed-balance and hitting equations: {unmarked_strip()}")
    print(f"Reachable and total four-count states: {[count_crossing(c) for c in (8, 12, 18)]}")
