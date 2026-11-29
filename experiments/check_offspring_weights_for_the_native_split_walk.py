"""Exact generator and product-marginal tests on the actual paired split-expander walk."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from check_split_expander_inlet_histories import topology as printed_topology
from offspring_weights_for_the_native_split_walk import (
    INDEX, SCALE, STATES, active_weight, arc_ports, matrix, multiply, shields,
    transpose, value, weights,
)
from paired_core_counts_in_the_split_walk import PairedCoreTopology


def spectral_bounds():
    rows = []
    for percent, left, lower in ((86, False, F(1, 130)), (100, False, F(1, 40)),
                                 (100, True, F(1, 40))):
        u = weights(percent, left=left)
        operators = transpose(matrix(percent)) if left else matrix(percent)
        following = multiply(operators, u)
        gains = [F(x, 100 * y) - 16 for x, y in zip(following, u) if y]
        assert min(gains) > lower and len(gains) == (260 if left else 380)
        if percent == 100 and not left:
            assert max(gains) < F(13, 500)
        rows.append((percent, left, len(gains), min(gains), max(gains)))
    return rows


def marked_changes():
    u = weights(86)
    def U(w, l, x):
        return F(value(u, w, l, x), SCALE)
    changes = ports = 0
    for w, l, mask in STATES:
        for j in range(w):
            if mask >> j & 1:
                gain = U(w, l, mask) - U(w, l, mask ^ (1 << j))
                assert 0 < gain < F(1, 3)
                changes += 1
    for w, l in ((w, l) for w in (7, 6) for l in (0, 1)):
        for tail, dest in arc_ports(w, l):
            d = 13 - w
            reference = F(43, 50) * sum(U(d, c, 1 << dest) for c in (0, 1))
            add = sum(min(U(d, c, x | (1 << dest)) - U(d, c, x)
                          for x in range(1 << d) if not x >> dest & 1) for c in (0, 1))
            saved = min(U(w, l, x) - U(w, l, x ^ (1 << tail))
                        for x in range(1 << w) if x >> tail & 1)
            assert reference < add
            assert reference - saved < (F(7, 100) if w == 7 else F(1, 100))
            ports += 1
    canonical = sum(U(w, l, x) for w, x in ((7, 5), (6, 50)) for l in (0, 1))
    full = sum(U(w, l, (1 << w) - 1) for w in (7, 6) for l in (0, 1))
    assert canonical > F(79, 50) and full < F(31, 8)
    return changes, ports, canonical, full


def literal_generator(model, graph, local, u):
    bits = [0] * model.clones
    for i, names in enumerate(graph.names):
        for j, v in enumerate(names):
            bits[v - 1] = (local[i] >> j) & 1
    drift = moves = 0
    for row in model.effective:
        if any(bits[abs(v) - 1] == (v > 0) for v in row):
            continue
        for lit in row:
            site, pos = graph.position[abs(lit)]
            width = graph.width[site]
            if pos < 2 * width:
                lane, slot = divmod(pos, width)
                mask = (local[site] >> (lane * width)) & ((1 << width) - 1)
                drift += value(u, width, lane, mask ^ (1 << slot)) - value(u, width, lane, mask)
            moves += 1
        moves += 3 - len(row)
    loss, _ = model.projected(bits)
    assert moves == 3 * loss
    return drift, loss, moves


def literal_controls():
    rng = Random(83267)
    u, exact = weights(86), weights(100)
    expected = multiply(matrix(100), exact)
    checks = choices = 0
    for k in (4, 9):
        model, _, _ = printed_topology(k, 2301 + k)
        graph = PairedCoreTopology(model, k)
        for i, (width, lane, mask) in enumerate(STATES):
            local = [0] * (2 * k)
            local[0 if width == 7 else k] = mask << (width * lane)
            actual, _, marks = literal_generator(model, graph, local, exact)
            assert 100 * actual == expected[i] - 1600 * exact[i]
            choices += marks
            checks += 1
        for _ in range(120):
            local = [rng.getrandbits(len(names)) if rng.randrange(4) else 0 for names in graph.names]
            actual, loss, marks = literal_generator(model, graph, local, u)
            p, q = shields(graph, local)
            total = active_weight(graph, local, u)
            assert F(actual, SCALE) >= F(total, 130 * SCALE) - F(7 * p + q, 100)
            assert F(total, SCALE) <= loss + F(p + q, 2)
            choices += marks
            checks += 1
    return checks, choices


def sparse_derivative(graph, left, denominator):
    """Return numerators of each true 3L marginal derivative over denominator squared."""
    masses = {}
    for w in (7, 6):
        row = {x << (w * l): left[INDEX[w, l, x]] for k, l, x in STATES
               if k == w and left[INDEX[w, l, x]]}
        row[0] = denominator - sum(row.values())
        assert row[0] >= 0
        masses[w] = row
    def bit_mass(w, mask):
        return sum(count for x, count in masses[w].items() if x & mask)
    results = {}
    for site in (0, graph.k):
        w = graph.width[site]
        remote = 13 - w
        losses = [(tail, denominator - bit_mass(remote, (1 << j) | (1 << (j + remote))))
                  for tail, _, j in graph.outgoing[site]]
        arrivals = [(pos, bit_mass(remote, 1 << tail)) for (i, pos), (_, tail) in graph.incoming.items()
                    if i == site]
        derivative = Counter()
        for raw, mass in masses[w].items():
            def flip(bit, rate):
                derivative[raw ^ (1 << bit)] += mass * rate
                derivative[raw] -= mass * rate
            for lane in (0, 1):
                for j in range(w):
                    tail, head = lane * w + j, lane * w + (j + 1) % w
                    if raw >> tail & 1 and not raw >> head & 1:
                        flip(tail, denominator)
                        flip(head, denominator)
                if w == 7 and raw >> (lane * w) & 1:
                    flip(lane * w, denominator)
            for tail, rate in losses:
                if raw >> tail & 1:
                    flip(tail, rate)
            for pos, rate in arrivals:
                if not raw & ((1 << pos) | (1 << (pos + w))):
                    flip(pos, rate)
                    flip(pos + w, rate)
        assert sum(derivative.values()) == 0
        results[w] = derivative
    return results


def product_marginals():
    k = 4
    model, _, _ = printed_topology(k, 9118)
    graph = PairedCoreTopology(model, k)
    left = weights(100, left=True)
    size = max(sum(a for a, (d, _, _) in zip(left, STATES) if d == w) for w in (7, 6))
    at_one = sparse_derivative(graph, left, size)
    at_half = sparse_derivative(graph, left, 2 * size)
    at_dilute = sparse_derivative(graph, left, 2048 * size)
    derivative = multiply(transpose(matrix(100)), left)
    checked = 0
    boundary = F(1)
    for k, (w, lane, x) in enumerate(STATES):
        key = x << (w * lane)
        a = at_half[w][key] - at_one[w][key]
        b = 2 * at_one[w][key] - at_half[w][key]
        assert 100 * a == size * (derivative[k] - 1600 * left[k])
        assert at_dilute[w][key] == 2048 * a + b
        assert 64 * at_dilute[w][key] >= 2048 * size * left[k]
        if b < 0:
            boundary = min(boundary, F(a, -b))
        checked += 1
    for w, d in at_dilute.items():
        limit = (1 << w) - 1
        assert all(v >= 0 for x, v in d.items() if x & limit and x >> w)
    assert (1 - F(1, 2048)) / 40 - F(17, 2048) > F(1, 64)
    assert F(1, 114) < boundary < F(1, 113)
    assert (F(31, 20 * 130) - F(1, 100)) / 3 == F(1, 1560)
    assert F(64, 18 * 8192) * F(1001, 1000) < F(1, 1560)
    return checked, boundary


if __name__ == "__main__":
    print("integer Perron intervals in three times native clock units", spectral_bounds(), flush=True)
    print("bit increments, inlet pairs, canonical and full weights", marked_changes(), flush=True)
    print("literal generator states and registered choices", literal_controls(), flush=True)
    print("dilute marginal polynomials and exact first sign boundary", product_marginals(), flush=True)
