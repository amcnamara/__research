"""Literal registered-threshold barrier on a connected proper degree-eight SAT frontend."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp, log
from random import Random

from anchored_independent_center_trap import zero_gauge
from passive_augmented_window_sample import AugmentedWindowRing
from repairing_printed_failed_clauses import failed, walk
from two_block_raw_spin_search import loss


def oriented_graph(k, rng):
    """Four disjoint matchings give a simple control with two arcs each way per site."""
    if k < 4:
        raise ValueError("need at least four vertices per shore")
    arcs, used = [], set()
    for lane in range(4):
        while True:
            match = list(range(k))
            rng.shuffle(match)
            edges = [(i, k+j) for i, j in enumerate(match)]
            if used.isdisjoint(edges):
                break
        used.update(edges)
        arcs.extend(edges if lane < 2 else [(v, u) for u, v in edges])
    return arcs


def pin_rows(x, y, a, b, d):
    rows = [(-x, a, b), (-y, a, b)]
    for u, v in ((0, 1), (1, 0), (1, 1)):
        guard = (-a if u else a, -b if v else b)
        rows.extend((guard+(d,), guard+(-d,)))
    return rows


def frontend(k, arcs):
    if (len(arcs) != 4*k or any(not 0 <= i < 2*k or not 0 <= j < 2*k or (i < k) == (j < k)
                                for i, j in arcs)
            or any(Counter(e[d] for e in arcs) != Counter({i: 2 for i in range(2*k)})
                   for d in (0, 1))):
        raise ValueError("expected a balanced bipartite orientation of a four-regular graph")
    rows = []
    for i in range(k):
        h = 4*k+3*i+1
        rows.extend(pin_rows(2*i+1, 2*i+2, h, h+1, h+2))
    for i, j in arcs:
        for x in (2*i+1, 2*i+2):
            rows.append((-x, 2*j+1, 2*j+2))
    return rows


def template_witness(rows):
    """Recover a perfect word from signed, permuted, compact rows of the family."""
    signs = Counter(v for row in rows for v in row)
    degree = Counter(abs(v) for row in rows for v in row)
    word = [0]*max(degree)
    work = [r for r in rows if all(degree[abs(v)] != 8 for v in r)]
    cores = {abs(v) for r in work for v in r}
    for x in cores:
        word[x-1] = int(signs[x] < signs[-x])
    for row in rows:
        if any(abs(v) in cores and degree[abs(v)] == 7 for v in row):
            for v in row:
                if degree[abs(v)] == 8:
                    word[abs(v)-1] = int(v < 0)
    if loss(word, rows):
        raise ValueError("the inferred template word fails a printed clause")
    return tuple(word)


def units(bits, pinned):
    """Site contribution to 24V from core pair and its two guards."""
    count = bits[0]+bits[1]
    if not count:
        return 0
    if not pinned:
        return 28
    if count == 2:
        return 24
    a, b = bits[2:4]
    return 24+9*(a+b)-6*a*b


def total_units(word, k):
    total = 0
    for i in range(2*k):
        guards = word[4*k+3*i:4*k+3*i+2] if i < k else ()
        total += units(tuple(word[2*i:2*i+2])+tuple(guards), i < k)
    return total


def local_checks():
    pins, crosses = 0, 0
    rows = pin_rows(1, 2, 3, 4, 5)
    for w in product(range(2), repeat=5):
        before = units(w, True)
        bad = [r for r in rows if failed(r, w)]
        active = any(w[:2])
        assert len(bad) >= active
        delta = 0
        for r in bad:
            for v in r:
                t = list(w)
                t[abs(v)-1] ^= 1
                delta += units(t, True)-before
                pins += 1
        assert delta >= -6*active
    for from_pinned in (False, True):
        rows = [(-1, 5, 6), (-2, 5, 6)]
        for w in product(range(2), repeat=8):
            bad = [r for r in rows if failed(r, w)]
            assert len(bad) == sum(w[:2])*int(not any(w[4:6]))
            for r in bad:
                delta = 0
                for v in r:
                    t = list(w)
                    t[abs(v)-1] ^= 1
                    delta += units(t[:4], from_pinned)-units(w[:4], from_pinned)
                    delta += units(t[4:], not from_pinned)-units(w[4:], not from_pinned)
                    crosses += 1
                assert delta >= 20
    return pins, crosses


def graph_controls(k, arcs):
    n = 2*k
    checked = 0
    for occupancy in product(range(3), repeat=n):
        a = sum(x > 0 for x in occupancy[:k])
        b = sum(x > 0 for x in occupancy[k:])
        size = a+b
        crossing = sum(bool(occupancy[i]) and not occupancy[j] for i, j in arcs)
        assert 5*crossing >= min(size, n-size) and crossing >= 2*abs(a-b)
        work = sum(occupancy[i] for i, j in arcs if not occupancy[j])
        minimum_units = 24*a+28*b
        maximum_units = minimum_units+12*sum(x == 1 for x in occupancy[:k])
        if a+work < F(n, 4):
            assert F(maximum_units, 24) < F(79*n, 156)
        if 32*minimum_units <= 17*n*24 and maximum_units*156 >= 79*n*24:
            assert 272*(20*work-6*a) >= 24*3*size
        checked += 1
    return checked


def h(t):
    return -sum(v*log(v) for v in (t, 1-t) if v)


def main():
    rng = Random(239018)
    pins, crosses = local_checks()
    small = oriented_graph(4, rng)
    boxes = graph_controls(4, small)
    assert h(F(1, 10))*4-2*log(2) < -.08
    assert 9*exp(1.5/16384)/(8*16384) < 1/6528
    assert F(17, 32)-F(79, 156) == F(31, 1248)
    checks = flips = decodes = 0
    for k in (4, 16, 64):
        arcs = small if k == 4 else oriented_graph(k, rng)
        rows = frontend(k, arcs)
        assert len(rows) == 16*k and all(len(set(map(abs, r))) == 3 for r in rows)
        assert max(Counter(abs(v) for r in rows for v in r).values()) == 8
        gauge, signed, _, _ = zero_gauge(rows)
        origin = tuple(gauge[i+1] for i in range(7*k))
        assert origin[:4*k] == (0,)*(2*k)+(1,)*(2*k)
        assert total_units(origin, k) == 28*k
        assert loss([0]*(7*k), rows) == loss(origin, signed) == 0
        assert loss([0]*(7*k), signed) == loss(origin, rows) >= 2*k
        if k == 4:
            ring = AugmentedWindowRing.from_frontend(signed, 1775*21504, 20, 4)
            assert len(ring.window) == 9 and max(map(len, ring.ports)) <= 59
        for _ in range(100):
            word = tuple(rng.randrange(2) for _ in origin)
            score = loss(word, rows)
            assert score == loss([x^y for x, y in zip(word, origin)], signed)
            full = total_units(word, k)
            if k == 4:
                before = 0
                for r in rows:
                    if failed(r, word):
                        for v in r:
                            changed = list(word)
                            changed[abs(v)-1] ^= 1
                            move = total_units(changed, k)-full
                            assert abs(move) <= 36
                            before += move
                            flips += 1
                if 79*2*k*24 <= 156*full and 32*full <= 17*2*k*24:
                    assert F(before, max(1, 72*score)) >= F(1, 6528)
            checks += 1
        end, score, step = walk(signed, (0,)*(7*k), F(len(rows), 32), 5000, rng)
        assert loss(end, signed) == score
        permutation_rng = Random(7253+k)
        for _ in range(15):
            labels = list(range(1, 7*k+1))
            permutation_rng.shuffle(labels)
            labels = [v*permutation_rng.choice((-1, 1)) for v in labels]
            shuffled = []
            for row in rows:
                emitted = [labels[abs(v)-1]*(1 if v > 0 else -1) for v in row]
                permutation_rng.shuffle(emitted)
                shuffled.append(emitted)
            permutation_rng.shuffle(shuffled)
            assert loss(template_witness(shuffled), shuffled) == 0
            decodes += 1
        print(f"{2*k} sites, {len(rows)} old rows, start loss {loss(origin, rows)}, "
              f"{step} flips, final loss {score}, threshold {F(len(rows), 32)}")
    print(f"{pins} pin and {crosses} crossing flips, {boxes} occupancy patterns, "
          f"{checks} gauged words, {flips} global literal transitions, {decodes} blind decodes")


if __name__ == "__main__":
    main()
