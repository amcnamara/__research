"""A missing syndrome loses the actual labels. Small discarded tails can pay exactly."""

from collections import Counter, defaultdict
from math import log2, sqrt

import numpy as np

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run
from heavy_partial_sums_on_a_coherent_cubic_tape import adjacent_lists, signal
from one_guard_readouts_by_binary_group_products import bits
from sidon_interfaces import rank


def tree_controls():
    """Route to the sixteen order-five graph points with a fixed high input bit."""
    c = 16
    words = sorted(y for y in cubic(5) if y & c)
    assert len(words) == 16
    gates = [None]*17
    gates[-1] = (0,1)
    gates[0] = (1 << 16,0)
    live = [(0,1)]
    j = 16
    for _ in range(4):
        nxt = []
        for mask,a in live:
            j -= 1
            gates[j] = mask,a
            nxt.extend([(mask ^ (1 << j),a),(1 << j,0)])
        live = nxt
    assert j == 1
    cols = [c]+[0]*16
    for y,(mask,a) in zip(words,live,strict=True):
        for k in bits(mask):
            cols[k] ^= c ^ y
        cols[16] ^= a*(c ^ y)
    assert all((val & c) == 0 for val in cols[1:])
    return gates,cols,words


def ignore_signal():
    g,h,want = tree_controls()
    m = len(g)
    # End controls are fixed at one. Only the fifteen tree controls are fair.
    tapes = [(1 << 16) | (i << 1) | 1 for i in range(1 << 15)]
    inputs = [run(g,z)[0] for z in tapes]
    mass = Counter(linear(h,x) for x in inputs)
    assert set(mass) == set(want) and set(mass.values()) == {2048}
    assert g[0] == (1 << 16,0)
    # Rank one. For epsilon 4/5 use the exact thresholds 2/5 and 2/25.
    left,blind,right = {0:{0:{0}}},{0:{0:{0}}},{m:{0:{0}}}
    miss = [0]*len(tapes)
    unpriced = 0
    for j in range(1,m):
        prefix,wrong,suffix = defaultdict(Counter),defaultdict(Counter),defaultdict(Counter)
        view = []
        mask = (1 << j)-1
        bare = {a:linear(h,run(g,a)[0]) for a in {z & mask for z in tapes}}
        for z,x in zip(tapes,inputs,strict=True):
            t = signal(g,j,x)
            u,v = linear(h,x & mask),linear(h,x & ~mask)
            prefix[t][u] += 1
            wrong[t][bare[z & mask]] += 1
            suffix[t][v] += 1
            view.append((t,u,v))
        assert len(prefix) <= (1 << rank([r >> j for r,_ in g[:j]]))
        left[j] = {t:{u for u,w in c.items() if 5*w > 2*sum(c.values())}
                   for t,c in prefix.items()}
        blind[j] = {t:{u for u,w in c.items() if 5*w > 2*sum(c.values())}
                    for t,c in wrong.items()}
        right[j] = {t:{v for v,w in c.items() if 25*w > 2*sum(c.values())}
                    for t,c in suffix.items()}
        for i,(t,u,v) in enumerate(view):
            miss[i] += u not in left[j][t] and v not in right[j][t]
            if j == 1:
                unpriced += u not in blind[j][t] and v not in right[j][t]
        if j == 1:
            assert left[j] == {1:{16}} and blind[j] == {1:{0}} and right[j] == {1:set()}
    good = adjacent_lists(g,h,0,cubic(5),left,right)
    bad = adjacent_lists(g,h,0,cubic(5),blind,right)
    assert unpriced == len(tapes) and max(miss) == 0
    assert good >= set(want) and bad.isdisjoint(want)
    print("17 controls, total, actual labels on correct/bare lists, missed at first cut",
          len(tapes),len(good.intersection(want)),len(bad.intersection(want)),unpriced)


def example(b,p,alpha):
    n = 1 << b
    graph = cubic(b)
    assert len({z >> b for z in graph}) == n
    state = np.zeros(n*n)
    state[n] = sqrt(1-p)
    state[0] = sqrt(p*(1-alpha))
    for z in graph-{0}:
        state[z] = sqrt(p*alpha/(n-1))
    assert abs(np.linalg.norm(state)**2-1) < 1e-12
    assert abs(sum(state[z]**2 for z in graph)-p) < 1e-12
    return state


def discarded(b,p,alpha,j,cap):
    """Closed-form singular spectrum for odd b. The two special words differ in one bit."""
    n = 1 << b
    d = 1 << min(j,2*b-j)
    if d <= cap:
        return 0.
    w = p*alpha/(n-1)
    bulk = (n//d)*w
    common = 1-(d-1)*bulk
    # For j <= b the lower x bits index the rows. Outputs from distinct
    # graph points use different columns. The spurious word shares one with
    # x=1. After b the suffix Gram is diagonal, but the special value can
    # be smaller than bulk if the zero graph word was entirely removed.
    delta = common-bulk
    off = (1-p)*w if j <= b else 0.
    shift = 2*off/(sqrt(delta*delta+4*off)+delta) if off else max(0.,-delta)
    return max(0.,(d-cap)*bulk-shift)


def tails():
    tests = 0
    for b in (3,5,7):
        for p in (1,1/b**2):
            for alpha in (1,0.375):
                state = example(b,p,alpha)
                for j in range(1,2*b):
                    singular = np.linalg.svd(state.reshape(-1,1 << j),compute_uv=False)
                    for cap in (1,b):
                        loss = sum(singular[cap:]**2)
                        assert abs(loss-discarded(b,p,alpha,j,cap)) < 1e-11
                        assert loss <= alpha*p + 1e-11
                        tests += 1
    print("direct singular-tail checks",tests)
    for b in (7,31,127,511):
        p = 1/b**2
        for alpha in (1,0.375):
            for cap in (1,b):
                ratios = [discarded(b,p,alpha,j,cap)/p for j in range(1,2*b)]
                assert max(ratios) <= alpha+1e-12
                observed = sum(ratios)/b
                assert observed <= 2*alpha+1e-12
                print("b, alpha, rank, sum of tails / (bp)",b,alpha,cap,round(observed,7))
                if b == 511:
                    assert observed >= 1.9*alpha


if __name__ == "__main__":
    ignore_signal()
    tails()
