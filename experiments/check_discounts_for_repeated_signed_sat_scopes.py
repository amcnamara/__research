"""Test the original quarter center, a uniform strict discount, and the two full-law prices."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, isqrt
from random import Random

from check_common_left_questions_at_the_odd_sat_price_crossing import ALPHA_HI, ALPHA_LO, log_interval, price
from discounting_incompatible_signed_sat_scopes import discounted_word
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters
from odd_sat_prices_on_multiply_signed_scopes import equally_incompatible_cycles, quarter_scope_word


def signed(s, corner):
    return tuple(-v if corner >> i & 1 else v for i, v in enumerate(s))


def incident_loss(rows, word):
    # Decode failure from signed clauses and then charge *every* occurrence with the same names.
    bad = {frozenset(map(abs, row)) for row in rows if all(word[abs(v)] == (v < 0) for v in row)}
    return sum(frozenset(map(abs, row)) in bad for row in rows)


def protected_fixture():
    parts = (((1, 2, 3), (4, 5, 6)), ((8, 9, 10), (4, 5, 6)),
             ((4, 5, 6), (1, 2, 3, 4)), ((1, 2, 7), (0, 4)),
             ((4, 8, 9), (0,)), ((3, 5, 11), (0,)), ((6, 10, 12), (0,)))
    rows = [signed(s, h) for s, holes in parts for h in holes]
    counts = Counter(abs(v) for row in rows for v in row)
    assert max(counts.values()) == 5
    mean = 0
    for left, right, b7, b11, b12 in product(range(2), repeat=5):
        word = {**dict.fromkeys((1, 2, 3), left), **dict.fromkeys((8, 9, 10), right),
                **dict.fromkeys((4, 5, 6), 0), 7: b7, 11: b11, 12: b12}
        mean += incident_loss(rows, word)
    assert F(mean, 32) == 2
    return rows


def check_source(rows):
    old = quarter_scope_word(rows)
    new, facts = discounted_word(rows)
    old_cost, new_cost = incident_loss(rows, old), incident_loss(rows, new)
    assert old.keys() == new.keys() and 4*old_cost <= len(rows)
    assert 57*new_cost <= 14*len(rows) and facts[-1] == new_cost
    assert not SharedRightCharacters(rows, new).patched
    return facts, old_cost


def check_old_words():
    stats = Counter()
    base = protected_fixture()
    rng = Random(374081)
    for _ in range(128):
        names = list(range(1, 13))
        rng.shuffle(names)
        transform = {i: names[i-1] * rng.choice((-1, 1)) for i in range(1, 13)}
        rows = [tuple(sorted((transform[abs(v)] * (1 if v > 0 else -1) for v in row),
                             key=lambda _: rng.random())) for row in base]
        rng.shuffle(rows)
        facts, _ = check_source(rows)
        assert facts[0] == 3 and facts[1] == 0
        stats["gauge and order controls with mixed fixed/paired endpoints"] += 1

    scope = (1, 2, 3)
    pairs = list(combinations(range(8), 2))
    for holes in combinations(range(8), 3):
        # Count literal mass over the whole chosen antipodal pair and the independent third coin.
        allowed = set(range(8))-set(holes)
        start = min(v for v in allowed if v ^ 7 in allowed)
        for outside in pairs:
            other = (1, 2, 4)
            rows = [signed(scope, h) for h in holes] + [signed(other, h) for h in outside]
            actual = 0
            for state, last in product((start, start ^ 7), range(2)):
                actual += incident_loss(rows, {1: state & 1, 2: state >> 1 & 1, 3: state >> 2, 4: last})
            facts, _ = check_source(rows)
            assert facts[3] == 2*actual
            assert F(actual, 4) <= F(len(rows)-1, 4)
            stats["saturated adjacent double signings"] += 1

    for shared in (0, 1, 2):
        second = (4, 5, 6) if shared == 0 else ((1, 4, 5) if shared == 1 else (1, 2, 4))
        for h1, h2 in product(pairs, repeat=2):
            for w1, w2 in ((2, 2), (2, 3), (3, 2)):
                rows = ([signed(scope, h) for h in h1] + [signed(scope, h1[0])]*(w1-2) +
                        [signed(second, h) for h in h2] + [signed(second, h2[1])]*(w2-2))
                facts, _ = check_source(rows)
                assert facts[1] == 2 and facts[3] == 2*len(rows) and facts[4] >= 2*max(w1,w2)
                stats["two-hole overlap and multiplicity controls"] += 1

    # Full proper-five inputs with a double, a second double, and a single per occurrence cycle.
    for n in (5, 13, 42):
        template = equally_incompatible_cycles(n, n, multiple=True)
        for _ in range(100):
            rows = [tuple(abs(v)*rng.choice((-1, 1)) for v in row) for row in template]
            facts, old = check_source(rows)
            stats["random full five-occurrence sources"] += 1
            stats["strict realized improvements over quarter-word tie rule"] += facts[-1] < old
    for k in (2, 3, 5, 8, 13):
        # Two independent three-uniform partitions on the same sites. Every factor has two holes.
        values = list(range(1, 3*k+1))
        for _ in range(30):
            p = values.copy()
            rng.shuffle(p)
            scopes = [tuple(sorted(q[i:i+3])) for q in (values, p) for i in range(0, 3*k, 3)]
            if len(set(scopes)) != 2*k:
                continue
            rows = [signed(s, c) for s in scopes for c in rng.sample(range(8), 2)]
            facts, old = check_source(rows)
            assert facts[1] == 2*k and 10*facts[2] >= 2*k
            stats["connected or disconnected clean two-hole sources"] += 1
            stats["strict realized improvements over quarter-word tie rule"] += facts[-1] < old
    return dict(stats)


def dyadic_price(spin, mean=38_000_000_000):
    """Price one pure type by integer level counts and the two-binomial survival formula."""
    levels = 1 << 25
    gap = 1810
    # Different proof of log_2(3), from log_2(4/3) and a positive atanh series.
    if spin == "mixed":
        lo2, hi2 = log_interval(F(1, 3))
        lo43, hi43 = log_interval(F(1, 7))
        low, high = 2-hi43/lo2, 2-lo43/hi2
    else:
        low, high = ALPHA_LO, ALPHA_HI
    # Round the two sorted-level counts outwards; bank loss is decreasing in quiet fraction.
    def quiet(h):
        return F(max(0, min(levels, levels-ceil((h-25)/gap))), levels)
    # Expected |log size - mean| <= 1+log_2(3)*sqrt(mean), including the simple odd remainder.
    # Projected collision tails: 24 exp(-mean/5) <= 1200/mean^2 for mean>0.
    height = 1+F(1585, 1000)*(isqrt(mean)+1)
    err = F(15, 2)*(F(1200, mean**2)+(6+height/gap)/levels)
    eps = F(1, 2**40)
    err += F(30, 10**10) + 915*(3*eps+5*eps/(1-eps)) + 15*eps
    return price(quiet(low*mean))-err, price(quiet(high*mean))+err


def check_prices():
    simple = dyadic_price("simple")
    mixed = dyadic_price("mixed")
    assert simple[1] < F(27489, 10000) < F(45, 16) < F(28167, 10000) < mixed[0]
    budget = F(14, 57)*151_050_000_000
    assert budget == F(148_400_000_000, 4)
    # The two genuine achieved equal-mass samples still fit even the least proved legal repetition.
    for u in (50_000_000_001, 151_050_000_001, 10**15):
        for k in (1, 11):
            n = 2*k*u
            selected = 5*k*38_000_000_000
            assert selected <= 2*n and F(2*selected*u, 5*n) == 38_000_000_000
    return [tuple(int(x*10**7) for x in interval) for interval in (simple, mixed)]


if __name__ == "__main__":
    print("Independent full-law endpoint floors at 10^-7", check_prices(), flush=True)
    print("Old-word and actual weighted leaf tests", check_old_words(), flush=True)
