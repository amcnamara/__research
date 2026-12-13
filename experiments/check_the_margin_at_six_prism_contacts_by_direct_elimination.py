"""Independent factor elimination on the unsimplified contact rows."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod, ceil, floor
from dataclasses import replace
from functools import cache
import networkx as nx

from six_path_contacts_at_two_closed_prism_endpoints import (
    CUT, SAFETY, contacts, join, signed, SixClosed, estimate)
from one_open_triangle_at_the_degree_six_prism_marker import estimate as earlier


def incidence(h):
    """Eliminate flag choices directly, preserving the five observed bits."""
    factors = []
    near = {i: set() for i in range(h.n)}
    marker = h.pairs[3]
    keep = (0, 1, 2) + marker
    for (a, b), c in zip(h.pairs, h.sources, strict=True):
        names = (a, b, c)
        # With c active its singleton cannot fire. Otherwise that singleton
        # is determined by vacancy of both ends.
        factors.append(
            (names, {(i, j, k): 1 for i, j, k in product((0, 1), repeat=3) if k <= i + j <= 1}))
        for v in names:
            near[v].update(set(names) - {v})
    free = set(near) - set(keep)
    width = 0
    while free:
        v = min(free, key=lambda x: (len(near[x]), x))
        free.remove(v)
        links = near.pop(v)
        width = max(width, len(links))
        for x in links:
            near[x].remove(v)
            near[x].update(links - {x})
        local = [f for f in factors if v in f[0]]
        factors = [f for f in factors if v not in f[0]]
        chosen = tuple(sorted(links))
        out = Counter()
        for bits in product(range(2), repeat=len(chosen)):
            env = dict(zip(chosen, bits))
            for s in [0, 1]:
                env[v] = s
                out[bits] += prod(table.get(tuple(env[x] for x in key), 0) for key, table in local)
        factors.append((chosen, out))
    full = Counter()
    for bits in product(range(2), repeat=len(keep)):
        env = dict(zip(keep, bits))
        w = prod(table.get(tuple(env[x] for x in key), 0) for key, table in factors)
        if w:
            full[bits] = w
    return full, width


def models():
    yield join(nx.Graph([(0, 1), (2, 3), (4, 5)]), range(6))
    for i in [0, 2]:
        yield contacts(nx.complete_bipartite_graph(2, 5), i)


def chosen_masks(h):
    """Backtrack all the tiny input's flags from incident local triples."""
    cells = list(zip(h.pairs, h.sources))

    def recurse(bits):
        again = True
        while again:
            again = False
            for (x, y), z in cells:
                local = [s for s in product(range(2), repeat=3)
                         if s[2] <= s[0] + s[1] <= 1 and all(bits.get(i, t) == t for i, t in zip((x, y, z), s))]
                if not local:
                    return
                for i, values in zip((x, y, z), zip(*local)):
                    if i not in bits and min(values) == max(values):
                        bits[i] = values[0]
                        again = True
        if len(bits) == h.n:
            yield {i for i, t in bits.items() if t}
        else:
            i = min(set(range(h.n)) - set(bits))
            for b in range(2):
                yield from recurse({**bits, i: b})
    return list(recurse({}))


def tiny_and_repeated():
    for j, h in enumerate(models()):
        got, width = incidence(h)
        assert width == 5
        if j == 0:
            a, b, c = 1, 9, 9
            masks = chosen_masks(h)
            assert len(masks) == 28 and len({frozenset(m) for m in masks}) == 28
            assert Counter(tuple(int(x in m) for x in (0, 1, 2, *h.pairs[3])) for m in masks) == got
            for inv in [False, True]:
                split = signed(h, inv)
                word_counts = Counter()
                for m in masks:
                    w = sum(1 << p for p in h.selection(m))
                    lifted = split.lift(w)
                    assert split.decode(lifted) == w
                    tap = ((lifted >> (split.program.marker - 1)) & 1) ^ inv
                    assert tap == bool(m.intersection(h.pairs[3]))
                    word_counts[tap] += 1
                assert word_counts == {0: 10, 1: 18}
        else:
            z, d = 35, (33 if j == 1 else 19)
            a = z**34
            b = z**10 * (z**6 + d**6)**4
            c = z**5 * d**5 * (z**6 + d**6)**4
            for inv in [False, True]:
                split = signed(h, inv)
                assert split.program.marker == (1 if inv else 4)
                assert split.rows[0] == tuple(9 * (h.n + 3) + i for i in [1, 2, 3])
                assert split.program.m == len(h.triples) == 20790
        assert got == {(1, 0, 0, 0, 0): a, (0, 0, 0, 0, 0): b,
                       (0, 0, 0, 1, 0): c, (0, 0, 0, 0, 1): c}
        print("flags, width, cells, XOR", h.n, width, len(
            got), float(F(2 * c, a + b + 2 * c)), flush=True)


LOW, HIGH = F(283, 1000), F(2874, 10000)
HEAT = F(1, 10**6)
SCHEDULES = {
    "same": (80, F(31534, 100000), F(13, 10000), 15),
    "short": (66, F(31503, 100000), F(1, 8000), 1600),
}


def envelope(x, n):
    """Outward enclosure from the literal root odds, also valid at a band edge."""
    q = 10**12
    lo, hi = floor(q * x), ceil(q * x)
    for _ in range(n):
        lo, hi = q**6 // (q + hi)**5, -(-q**6 // (q + lo)**5)
    return F(lo, q), F(hi, q)


def profile(x):
    """Use occupied root odds x rather than vacancies."""
    r = 1 + x
    a = r**5
    b = 1 + 1 / r**6
    return 2 * b**4 / (a + (a + 2) * b**4)


def margin(depth, cut, heat):
    assert depth % 2 == 0
    low = profile(envelope(HIGH, depth)[0])
    high = profile(envelope(LOW, depth)[1])
    return min(high - cut, cut - low) - F(1, 4) - heat


def parameters():
    assert LOW * (1 + LOW)**5 < 1 < HIGH * (1 + HIGH)**5
    assert 5 / (1 + HIGH)**6 > F(109, 100)
    assert (1 + LOW)**-5 > HIGH and (1 + HIGH)**-5 < LOW
    assert HIGH - LOW < F(1, 200)
    c_low, c_high = profile(F(73, 100)), profile(F(65, 1000))
    coarse = min(c_high - CUT, CUT - c_low) - F(1, 4)
    assert coarse > HEAT + SAFETY and c_high - c_low < F(1, 2) + 2 * F(1, 4096)
    assert margin(80, CUT, F(1, 4096)) > F(6, 10000)
    # No earlier depth separates *these endpoints* even with zero thermal error.
    for n in range(66):
        lo, hi = envelope(LOW, n), envelope(HIGH, n)
        assert max(profile(lo[0]) - profile(hi[1]), profile(hi[0]) - profile(lo[1])) < F(1, 2)
    for key, (n, cut, gamma, repeats) in SCHEDULES.items():
        r = margin(n, cut, HEAT)
        print(key, n, "net margin", float(r), repeats)
        assert r > gamma and repeats * gamma**2 >= F(1, 200)**2
        assert (repeats - 1) * gamma**2 < F(1, 200)**2


def calibrated_estimate(g, eps, delta, ask, *, mode="same"):
    """Use exactly the parent insertion controller and any physical XOR sampler."""
    depth, cut, _, times = SCHEDULES[mode]

    def compare(plan, trials):
        assert (plan.repeats, plan.tail) == (5, 4)
        p = plan.base
        assert p.amplifier >= 80 and not p.amplifier % 2
        tuned = replace(p, amplifier=p.amplifier - 80 + depth)
        job = SixClosed(tuned, 5, 4)
        n = times * trials
        hits = ask(job, n)
        if not 0 <= hits <= n:
            raise ValueError("invalid XOR count")
        return trials if hits * cut.denominator >= n * cut.numerator else 0
    return earlier(g, eps, delta, compare, error=F(1, 4))


@cache
def totals(n, edges, root):
    """Exact source counts for a small calibration audit. No sampling calls."""
    masks = [(1 << u) | (1 << v) for u, v in edges]
    all_sets = [s for s in range(1 << n) if all(m & s != m for m in masks)]
    return F(sum(not (s >> root & 1) for s in all_sets), len(all_sets))


def schedule(g):
    m = 2 * len(g)
    eps, delta = F(1, 5), F(1, 10)
    tau = eps / (200 * m)
    j = 3 * m * ceil(1 / tau).bit_length()
    old = 20000 * ceil(j / delta).bit_length()
    rounds = 0
    while F(1, 2**(1 + rounds)) > tau:
        rounds += 1
    expected = 3 * m * rounds
    truth = {7: 8, 12: 127, 14: 64}[len(g)]
    for key in ("parent", "same", "short"):
        depth, cut, gamma, times = SCHEDULES.get(key, (80, CUT, SAFETY, 2500))
        field_lo = F(1, 2)
        field_hi = F(1)
        decisions = 0
        cost = 0

        def challenge(job, n):
            nonlocal decisions, cost, field_lo, field_hi
            p = job.base
            assert n == times * old
            d = p.amplifier - depth
            assert d >= 0 and d % 2 == 0
            assert F(109, 100)**d * tau / 8 > F(1, 200)
            assert d == 0 or F(109, 100)**(d - 2) * tau / 8 <= F(1, 200)
            # Price the real one-root signal. The obsolete two-root connector is absent.
            leaves = 5**p.amplifier
            assert leaves * 5**(80-depth) == 5**(d+80)
            branches = (leaves-1)//4
            edges = 5*branches + leaves*(p.graph.size()+p.field.size+sum(p.field.sides)+1)
            vertices = branches + leaves*(len(p.graph)+p.field.size)
            assert job.size() == (vertices, edges)
            service_variables = 486*(45+34*edges)
            bundles = 38*((3*service_variables+8)//6)*2
            assert job.inventory()['bundles'] == bundles
            assert job.inventory()['pivots'] == bundles*(7*(2*bundles+31)+6)//2
            assert 13*bundles+217 >= 20
            graph = p.graph
            q = totals(len(graph), tuple(sorted(graph.edges)), p.root)
            threshold = (field_lo + field_hi) / 2
            x = q * p.field.ratio
            lo, hi = envelope(x, p.amplifier)
            if q <= threshold - tau:
                assert profile(hi) - F(1, 4) - HEAT > cut + gamma
                want_high = True
            elif q >= threshold + tau:
                assert profile(lo) + F(1, 4) + HEAT < cut - gamma
                want_high = False
            else:
                # Vary the reply in the comparison slack interval.
                want_high = (decisions % 2 == 1)
            if want_high:
                field_hi = threshold
            else:
                field_lo = threshold
            decisions += 1
            cost += n
            if decisions % rounds == 0:
                assert field_hi - field_lo <= tau and abs((field_hi + field_lo) / 2 - q) <= 2 * tau
                field_lo, field_hi = F(1, 2), F(1)
            # Challenge integer rounding at the closest empirical count per verdict.
            return ceil(cut * n) - int(not want_high)

        z = (estimate(g, eps, delta, challenge) if key == "parent" else
             calibrated_estimate(g, eps, delta, challenge, mode=key))
        assert abs(z - truth) < eps * truth and decisions == expected and cost == expected * times * old
        print(
            len(g),
            key,
            "decisions, trials, estimated from synthetic replies",
            decisions,
            cost,
            float(z),
            flush=True)


if __name__ == '__main__':
    parameters()
    tiny_and_repeated()
    schedule(nx.complete_graph(7))
    schedule(nx.complete_bipartite_graph(6, 6))
    schedule(nx.disjoint_union(nx.complete_graph(7), nx.complete_graph(7)))
