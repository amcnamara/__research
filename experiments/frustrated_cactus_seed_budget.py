"""Exact checks of shared ground-state seeds under the frustrated triangle channel."""

from fractions import Fraction
from itertools import product
from math import comb, log

from frustrated_cactus_cluster import direct_spin_rows, moment, wall_words


def parameters(t, s):
    v = 3 / (3 + t ** 2)
    gamma = (1 - t ** 2) / 4
    location = ((1 - t) * (1 - t / 2)) ** s
    visible = v + (1 - v) * gamma ** s
    delta = location / visible
    tilted = (v ** 2 / visible) / (v ** 2 / visible + (1 - v) ** 2 / (1 - visible))
    return v, visible, delta, tilted


def conditional_ratio(seed, outcome, delta):
    visible = sum(y != 3 for y in outcome)
    hits = sum(x == y for x, y in zip(seed, outcome))
    return (1 + 2 * delta) ** hits * (1 - delta) ** (visible - hits)


def menu_ratio(menu, t, s):
    k = len(menu[0][0])
    _, _, delta, tilted = parameters(t, s)
    ratio = 0
    layer_checks = {}
    for outcome in product(range(4), repeat=k):
        mask = tuple(y != 3 for y in outcome)
        m = sum(mask)
        likelihood = sum(w * conditional_ratio(seed, outcome, delta) for seed, w in menu)
        assert likelihood >= (1 - delta) ** m
        ratio += (tilted / 3) ** m * (1 - tilted) ** (k - m) / likelihood
        layer_checks[mask] = layer_checks.get(mask, 0) + likelihood / 3 ** m
    assert all(total == 1 for total in layer_checks.values()) and ratio >= 1
    return ratio


def direct_checks():
    k = 2
    words = wall_words(k, (1 << 7) - 1)
    seeds = list(product(range(3), repeat=k))
    spin_index = {seed: words.index(sum(1 << (3 * i + label) for i, label in enumerate(seed)))
                  for seed in seeds}
    menus = [
        [(seeds[0], Fraction(1))],
        [(seed, Fraction(1, 3)) for seed in seeds if seed[0] == seed[1]],
        [(seed, Fraction(1, 9)) for seed in seeds],
        [(seed, Fraction(i + 1, 45)) for i, seed in enumerate(seeds)],
        [(seeds[1], Fraction(1, 7)), (seeds[5], Fraction(2, 7)), (seeds[-1], Fraction(4, 7))],
    ]
    checked = 0
    for t in (Fraction(1, 10), Fraction(1, 3), Fraction(4, 5)):
        denominator, rows = direct_spin_rows(k, words, t)
        weights = [t ** word.bit_count() for word in words]
        z = sum(weights)
        for menu in menus:
            q = [Fraction(0)] * len(words)
            for seed, weight in menu:
                q[spin_index[seed]] += weight
            for s in range(1, 6):
                q = [sum(p * x for p, x in zip(q, column)) / denominator for column in zip(*rows)]
                direct = sum(w ** 2 / p for w, p in zip(weights, q)) / z ** 2
                relative = menu_ratio(menu, t, s)
                assert direct == relative * moment(k, t, s, uniform_ground=True)
                if menu == menus[1]:
                    assert relative > 1
                if menu == menus[2]:
                    assert relative == 1
                checked += 1
    return checked, [float(menu_ratio(menus[1], Fraction(1, 3), s)) for s in (1, 2, 3)]


def tilt_checks():
    checked = 0
    for t, s in product((Fraction(1, 10), Fraction(1, 3), Fraction(4, 5)), (1, 2, 5)):
        _, _, delta, _ = parameters(t, s)
        lifted = (1 + 2 * delta) / 3
        for m in (0, 1, 2, 5, 12, 25):
            original = [Fraction(comb(m, h) * 2 ** (m - h), 3 ** m) for h in range(m + 1)]
            values = [(1 + 2 * delta) ** h * (1 - delta) ** (m - h) for h in range(m + 1)]
            tilted = [comb(m, h) * lifted ** h * (1 - lifted) ** (m - h) for h in range(m + 1)]
            assert [p * w for p, w in zip(original, values)] == tilted
            assert sum(tilted) == 1
            mean = sum(float(p) * log(x) for p, x in zip(tilted, values))
            common_mean = m * (float(lifted) * log(1 + 2 * delta) + float(1 - lifted) * log(1 - delta))
            assert abs(mean - common_mean) < 1e-12
            for cutoff in (Fraction(3, 2), Fraction(2), Fraction(5), Fraction(16)):
                preserved = sum(p * w for p, w in zip(original, values) if w <= cutoff)
                lost = sum(p for p, w in zip(tilted, values) if w > cutoff)
                assert preserved + lost == 1
                checked += 1
    return checked


if __name__ == "__main__":
    cases, ratios = direct_checks()
    print(f"Verified {cases} joint-menu moments against exact global spin and bond iteration.")
    print("Shared singleton seed / independent-seed moment at t=1/3  " + ", ".join(f"{r:.9f}" for r in ratios))
    print(f"Verified {tilt_checks()} truncated likelihood masses with their tilted binomial tails.")
