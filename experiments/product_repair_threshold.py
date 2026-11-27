"""Exact controls for independent-set repair with forest evidence."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt


def flip(word, v):
    return word[:v] + (1 - word[v],) + word[v + 1:]


def pair_cost(pair):
    return ((1, 1), (2, 0))[pair[0]][pair[1]]


def score(x):
    # The two unary failures at site 3 sum to a constant.
    return (pair_cost((x[0], x[1])) + pair_cost((x[2], x[5]))
            + int(x[1] == x[2] == 1) + int(x[3] == 0) + int(x[3] == 1))


def joint_probability(x):
    prob = F(2, 5) if x[0] else F(3, 5)
    for u, v in ((0, 1), (0, 2), (0, 3), (3, 4), (4, 5)):
        prob *= F(3, 4) if x[u] == x[v] else F(1, 4)
    return prob


def check_repair():
    words = tuple(product(range(2), repeat=6))
    law = {x: joint_probability(x) for x in words}
    assert sum(law.values()) == 1
    active = tuple(v for v in range(6) if any(score(x) != score(flip(x, v)) for x in words))
    assert active == (0, 1, 2, 5)

    for labels in product(range(2), repeat=4):
        raw = sum(p for x, p in law.items() if tuple(x[v] for v in active) == labels)
        root, left, middle, last = labels
        compressed = F(2, 5) if root else F(3, 5)
        for child in (left, middle):
            compressed *= F(3, 4) if root == child else F(1, 4)
        # The retained 0 -> 5 path had three binary symmetric transitions.
        compressed *= F(9, 16) if root == last else F(7, 16)
        assert raw == compressed

    def conditional(table, pins):
        bucket = [x for x in words if all(x[v] == label for v, label in pins.items())]
        return sum(law[x] * table[x] for x in bucket) / sum(law[x] for x in bucket)

    tests = 0
    for sites in ((0, 2), (1, 5), (0, 5)):
        improved = {}
        for x in words:
            brute = min(score(y) for y in words if all(x[v] == y[v] for v in range(6)
                                                       if v not in sites))
            total_gain = sum(max(0, score(x) - score(flip(x, v))) for v in sites)
            assert brute == score(x) - total_gain
            improved[x] = brute
        # Pin an inactive junction or leave it unpinned. All native scopes remain free.
        for evidence in ({}, {3: 0}, {3: 1}, {4: 0}, {4: 1}, {3: 1, 4: 0}):
            pins = dict(evidence)
            before = conditional({x: score(x) for x in words}, pins)
            after = conditional(improved, pins)
            assert after < before
            expected = after
            for v in range(6):
                if v in pins or v in sites:
                    continue
                new_value, choice = min((conditional(improved, {**pins, v: b}), b)
                                        for b in (0, 1))
                assert new_value <= expected
                expected = new_value
                pins[v] = choice
            actual = min(score(x) for x in words
                         if all(x[v] == b for v, b in pins.items()))
            assert actual == expected
            tests += 1
    print(f"4 active sites, 16 compressed probabilities, 192 word repairs, {tests} pinned greedy runs")


def check_no_slack():
    m = 144
    s = isqrt(m) // 4
    threshold = m - s
    fair_win = F(sum(comb(2 * m, j) for j in range(threshold)), 2 ** (2 * m))
    assert fair_win - F(1, m) > F(1, 4)
    p = F(1, 2) - F(1, m * m)
    assert (1 - p) * pair_cost((0, 0)) + p * pair_cost((0, 1)) == 1
    assert (1 - p) * pair_cost((1, 0)) + p * pair_cost((1, 1)) == 1 + F(2, m * m)
    # Even two pins in different pairs cannot cut the untouched cost below threshold.
    assert m - 2 > threshold
    print(f"{m} pairs, fixed threshold {threshold}, true hit probability > 1/4, "
          f"X-first greedy loss >= {m - 2} with up to two pins")


if __name__ == "__main__":
    check_repair()
    check_no_slack()
