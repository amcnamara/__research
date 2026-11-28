"""Print a bounded-occurrence linear signed formula for the three-matching truth walk."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from random import Random

from truth_heat_bath_for_three_matchings import TruthHeatBath

LAYERS = 3070
POSITIVE = 264
LOW_FAILURE = F(1253, 20000)
SHELL_FAILURE = F(1257, 10000)
LOSS_FROM_DELETIONS = F(1, 100000)


def cubic_backbone(n):
    """Variable names are edges of a cubic cycle with its diametric matching."""
    if n < 6 or n % 6:
        raise ValueError("the variable count must be a multiple of six")
    count = 2*n//3
    stars = [[] for _ in range(count)]
    edges = [(v, (v+1) % count) for v in range(count)] + [(v, v+count//2) for v in range(count//2)]
    for j, (u, v) in enumerate(edges, 1):
        stars[u].append(j)
        stars[v].append(j)
    return [tuple(row) for row in stars]


def linear_formula(n, rng, layers=LAYERS, positives=POSITIVE):
    """Keep each new row only if its three unordered pairs are still unused."""
    if not 0 <= positives <= layers:
        raise ValueError("invalid layer counts")
    rows = cubic_backbone(n)
    used = {tuple(sorted(pair)) for row in rows for pair in combinations(row, 2)}
    dropped = 0
    for layer in range(layers):
        order = list(range(1, n+1))
        rng.shuffle(order)
        for j in range(0, n, 3):
            a, b, c = order[j:j+3]
            pairs = [tuple(sorted(pair)) for pair in combinations((a, b, c), 2)]
            if any(pair in used for pair in pairs):
                dropped += 1
                continue
            used.update(pairs)
            rows.append((a, b, c) if layer < positives else (-a, -b, c))
    return rows, dropped


def lower_rate(l, u, threshold):
    """Certified natural-log exponent over the full Hamming-density interval [l,u]."""
    w = F(POSITIVE, LAYERS)
    g = w*(1-u)**3+(1-w)*l*l*(1-u)
    assert threshold < g < F(1, 2)
    entropy = min(F(347, 500), F(155, 1000)+F(1792, 1000)*u)
    return F(LAYERS, 3)*(g-threshold)**2/(2*g*(1-g))-entropy


def entropy_proxy_upper(l, u):
    w = F(POSITIVE, LAYERS)
    pos = 3*u*u*(1-l)+F(8, 5)*u**3
    mixed = (1-l)**3+2*u*u*(1-l)+F(8, 5)*u*(1-l)**2
    return w*pos+(1-w)*mixed


def certify():
    for x, value in ((F(347, 500), 2), (F(155, 1000), F(7, 6)), (F(1792, 1000), 6)):
        assert sum(x**j/factorial(j) for j in range(15)) > value
    intervals = [(F(0), F(2, 3), LOW_FAILURE), (F(16, 25), F(33, 50), SHELL_FAILURE)]
    gaps = []
    for start, end, a in intervals:
        step = (end-start)/1024
        checks = []
        for j in range(1024):
            left = start+j*step
            checks.append(lower_rate(left, left+step, a))
            if a == SHELL_FAILURE:
                assert entropy_proxy_upper(left, left+step) < F(51, 100)
        gaps.append(min(checks))
    assert min(gaps) > F(9, 1000)
    assert F(LAYERS, 3)*2*F(6, 100)**2/F(8, 5)**2-F(347, 500) > 2
    small, large = 1-LOSS_FROM_DELETIONS, 1+F(2, LAYERS)
    assert LOW_FAILURE-LOSS_FROM_DELETIONS > large/16
    assert F(57, 100)+F(8, 5)*F(2, LAYERS)+F(1, 2**355)*large < F(572, 1000)
    loss_gap = SHELL_FAILURE-LOSS_FROM_DELETIONS-(F(1, 8)+F(1, 200000))*large
    log_cost = F(572, 1000)-F(55, 100)*small
    bits = 356*loss_gap-log_cost
    assert bits > F(19, 100)
    return gaps, bits


def finite():
    from collections import Counter
    rng = Random(64917)
    totals = []
    for n, d, p in ((12, 6, 1), (36, 12, 2), (1200, 30, 3)):
        rows, dropped = linear_formula(n, rng, d, p)
        pairs = [tuple(sorted(map(abs, pair))) for row in rows for pair in combinations(row, 2)]
        assert len(set(pairs)) == len(pairs) and len(rows) == 2*n//3+n*d//3-dropped
        counts = Counter(abs(v) for row in rows for v in row)
        assert min(counts.values()) >= 2 and max(counts.values()) <= d+2
        bath = TruthHeatBath(rows, F(1, 2))
        assert bath.loss((1 << n)-1) == 0
        totals.append((n, len(rows), dropped))
    # Marginal of any layer on three specified permuted positions at a fixed Hamming count.
    from math import comb, perm
    checked = 0
    for n in (6, 9, 12):
        for k in range(n+1):
            for z in product(range(2), repeat=3):
                count = sum(z)
                raw = F(perm(k, count)*perm(n-k, 3-count), perm(n, 3))
                given = F(comb(n-3, k-count), comb(n, k)) if 0 <= k-count <= n-3 else F(0)
                assert raw == given
                checked += 1
    return totals, checked


if __name__ == '__main__':
    gaps, bits = certify()
    print("2048 rational intervals, lower-tail margins", *(float(x) for x in gaps))
    print("stationary barrier in bits per initial triple", float(bits))
    print("linear printed controls and conditional layer probabilities", *finite())
