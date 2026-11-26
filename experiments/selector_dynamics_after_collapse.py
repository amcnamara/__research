"""Finite comparisons for collapsed ordered blocks and private positive-unit padding."""

from fractions import Fraction
from itertools import product

from interior_selector_marginal import (
    A, W, all_words, bridge, equality_controls, mul, private, trace_chain, work_controls,
)


def upward_events(k):
    size = 1 << k
    for mask in range(1, 1 << size):
        def contains(x):
            return mask >> x & 1
        if all(not contains(x) or all(contains(x | (1 << j)) for j in range(k))
               for x in range(size)):
            yield [x for x in range(size) if contains(x)]


def projection(mask, coordinates):
    return sum(((mask >> v) & 1) << j for j, v in enumerate(coordinates))


def block_condition(table, coords, exterior):
    den = 0
    out = [0] * (1 << len(coords))
    sites = sum(1 << i for i in coords)
    for t, mass in enumerate(table):
        if t & ~sites == exterior:
            den += mass
            out[projection(t, coords)] += mass
    return [Fraction(v, den) for v in out]


def physical_mass(controls, t):
    pieces = [mul(private(c), bridge(1)) for c in controls]
    pieces.append(mul(private(t, True), bridge(1, 1)))
    return trace_chain(pieces)


def collapsed_checks():
    lam = Fraction(15*A+3, 15*A+5)
    rho = Fraction(W+2, W-1)
    delta = 2
    local_bound = lam**-5 * rho**(2*(5+2*delta+1))
    upper = []
    lower = []
    for mask in range(8):
        t = tuple(mask >> i & 1 for i in range(3))
        cut = equality_controls(t).count(0)
        upper.append(lam**cut * local_bound**sum(t))
        lower.append(lam**cut * local_bound**(-sum(t)))

    controls_cache = {}
    counts = 0
    for old_x in (0, 1, None):
        target = [0] * 8
        for t, x, s, y in all_words():
            if old_x is not None and x != old_x:
                continue
            controls = work_controls(t, x, s, y, False) + tuple(equality_controls(t))
            key = controls, t[0]
            if key not in controls_cache:
                controls_cache[key] = physical_mass(*key)
            target[sum(bit << i for i, bit in enumerate(t))] += controls_cache[key]
        for pattern in range(1, 8):
            coords = tuple(i for i in range(3) if pattern >> i & 1)
            outside = [mask for mask in range(8) if not mask & pattern]
            for ext in outside:
                p = block_condition(target, coords, ext)
                for other in outside:
                    if ext & other != ext:
                        continue
                    q = block_condition(upper, coords, other)
                    low = block_condition(lower, coords, ext)
                    high = block_condition(target, coords, other)
                    for event in upward_events(len(coords)):
                        assert sum(p[i] for i in event) <= sum(q[i] for i in event)
                        assert sum(low[i] for i in event) <= sum(high[i] for i in event)
                        counts += 2
    return counts


def unit_charge():
    cases = 0
    for k in range(1, 6):
        for b in range(2):
            for w in product(range(2), repeat=k):
                for s in product(range(2), repeat=k):
                    pins = sum(not b and wi for wi in w)
                    broken_gates = sum(si != (b and not wi) for wi, si in zip(w, s))
                    failed_clauses = sum(si and not wi for wi, si in zip(w, s))
                    assert pins + broken_gates + failed_clauses >= sum(wi != b for wi in w)
                    cases += 1
    return cases


def global_sampler():
    lam = Fraction(15*A+3, 15*A+5)
    q = lam  # triangle expansion two, each selector in one work clause
    work = lambda t, x: (t[0] or not x, t[1] or x, not t[2] or x)
    ideal = {}
    actual = {}
    correction = {}
    for t in product(range(2), repeat=3):
        for x in range(2):
            controls = tuple(map(int, work(t, x))) + tuple(equality_controls(t))
            ideal[t, x] = lam**controls.count(0)
            m = len(controls) + 1
            norm = (15*A+5)**(m-1) * (3*W) * W**m
            actual[t, x] = Fraction(physical_mass(controls, t[0]), norm)
            correction[t, x] = actual[t, x]/ideal[t, x]
    bminus, bplus = Fraction(W-1, W), Fraction(W+2, W)
    homogeneous = {(t, x): val for (t, x), val in ideal.items() if len(set(t)) == 1}
    total = sum(actual.values())
    base = sum(homogeneous.values())
    rate = {}
    back = {}
    for (t, x), val in actual.items():
        b = int(sum(t) >= 2)
        dist = sum(ti != b for ti in t)
        initial = homogeneous[(b,)*3, x]
        proposal = initial/base * q**dist/(1+q)**3
        accept = val/(bplus**m * initial * q**dist)
        assert accept <= 1
        rate[t, x] = proposal * accept
        if not dist:
            accept_back = bminus**m / correction[t, x]
            assert accept_back <= 1
            back[t, x] = val/total * accept_back
    for key in actual:
        assert rate[key]/sum(rate.values()) == actual[key]/total
    for key in homogeneous:
        assert back[key]/sum(back.values()) == homogeneous[key]/base
    assert min(sum(rate.values()), sum(back.values())) >= (bminus/bplus)**m/(1+q)**3
    return len(rate), len(back)


if __name__ == '__main__':
    comparisons = collapsed_checks()
    witnesses = unit_charge()
    forward, reverse = global_sampler()
    print(f"{comparisons} exact conditional block stochastic-order tests on a physical ring; "
          f"{witnesses} private-unit violation charges; {forward} forward and {reverse} reverse sampling masses.")
