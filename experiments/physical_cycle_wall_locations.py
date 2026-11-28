"""Check the gate involution, physical transfer ratios and conditioned wall positions."""

from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

from equality_cycle_cluster_burn_in import advance, count_kernel, wall_word
from interior_selector_marginal import A, IDENTITY, W, bridge, mul, private, trace_chain
from sampler_local_views import mgg_edges


def packet(selector, aux, first, tail):
    row = (selector, 1 - first, aux)
    return tuple(int(row != (a, b, 1 - (a & b))) for a, b in product(range(2), repeat=2)) + (int(not aux or tail),)


def edge_slots(left, right, slot, selectors, auxiliaries):
    literals = ((1 - left, right), (left, 1 - right))
    return tuple(c for j in range(2) for c in packet(selectors[j], auxiliaries[j], *literals[j ^ slot]))


def check_slots():
    tested = 0
    for left, right, slot, a, b, u, v in product(range(2), repeat=7):
        initial = edge_slots(left, right, slot, (a, b), (u, v))
        assert initial == edge_slots(1 - left, 1 - right, 1 - slot, (a, b), (u, v))
        tested += 1
    return tested


def controls(x, order, selectors, gates, rewards, selector_edges):
    n = len(x)
    pins = [int(a or not v) for a, v in zip(selectors, x)]
    work = [edge_slots(x[i], x[(i + 1) % n], order[i], selectors[n+2*i:n+2*i+2], gates[2*i:2*i+2]) for i in range(n)]
    body = pins + [c for pair in work for c in pair]
    body.extend(int(t or not y) for t, y in zip(selectors, rewards))
    for u, v in selector_edges:
        body.extend((int(not selectors[u] or selectors[v]), int(not selectors[v] or selectors[u])))
    return body, pins, work


def check_physical_pairs():
    # Literal 341/342 transfer matrices, with short fixed repetitions for this control.
    rng = Random(419)
    n, k = 5, 2
    side = isqrt(3 * n - 1) + 1
    ns = side**2
    edges = mgg_edges(side)
    lam = Fraction(15 * A + 3, 15 * A + 5)
    rho = Fraction(W**k + 2, W**k - 1)
    minus, plus = lam / rho**2, lam * rho**2
    boundary_factor = minus**-20
    ordinary = [mul(private(c), bridge(k)) for c in range(2)]
    probe = [mul(private(c, probe=True), bridge(k, 1)) for c in range(2)]
    count = 0
    for _ in range(64):
        left = [0, 0, 0, 1, rng.randrange(2)]
        right = [0, 1, 1, 1, left[-1]]
        order = [rng.randrange(2) for _ in range(n)]
        switched = order.copy()
        switched[1] ^= 1
        sel = [rng.randrange(2) for _ in range(ns)]
        gates = [rng.randrange(2) for _ in range(2*n)]
        rewards = [rng.randrange(2) for _ in range(ns)]
        body0, pins0, rows0 = controls(left, order, sel, gates, rewards, edges)
        body1, pins1, rows1 = controls(right, switched, sel, gates, rewards, edges)
        inactive = 2 - sel[1] - sel[2]
        assert sum(pins0) - sum(pins1) == inactive
        assert all(rows0[e] == rows1[e] for e in (1, 3, 4))
        assert sum(a != b for a, b in zip(body0, body1)) <= inactive + 20
        index = list(range(len(body0)))
        rng.shuffle(index)
        def weight(body):
            return trace_chain([ordinary[body[i]] for i in index] + [probe[sel[0]]])
        actual = Fraction(weight(body1), weight(body0))
        assert minus**inactive / boundary_factor <= actual <= boundary_factor * plus**inactive
        count += 1
    return count


def check_orientation_fibers():
    # Two disjoint windows in an actual eight-site wall chain.
    n = 8
    lam = Fraction(1, 3)
    t = 2 * lam / (1 + lam**2)
    rows = count_kernel(n, t)
    law = {j: Fraction(j == 0) for j in rows}
    words = [sum(v << i for i, v in enumerate((0, a, a, 1, 0, b, b, 1)))
             for a, b in product(range(2), repeat=2)]
    counts = [wall_word(x, n).bit_count() for x in words]
    assert len(set(counts)) == 1
    for _ in range(5):
        law = advance(law, rows)
        masses = [law[j] for j in counts]
        assert all(m / sum(masses) == Fraction(1, 4) for m in masses)
    totals = [lam ** x.bit_count() for x in words]
    p = lam**2 / (1 + lam**2)
    assert [v / sum(totals) for v in totals] == [(1-p)**2, p*(1-p), p*(1-p), p**2]
    field = Fraction(1, 2)
    calibrated = [t**j * field**x.bit_count() for x, j in zip(words, counts)]
    middle = field**2 / (1 + field**2)
    assert p < middle < Fraction(1, 2)
    assert [v / sum(calibrated) for v in calibrated] == [
        (1-middle)**2, middle*(1-middle), middle*(1-middle), middle**2]
    return len(words)


def marginalized_three_site_ratio():
    """Sum all slots, selectors, gates, rewards and spins on a literal small ring."""
    ordinary = [mul(private(c), bridge(2)) for c in range(2)]
    probe = [mul(private(c, probe=True), bridge(2, 1)) for c in range(2)]
    def matrix_product(matrices):
        result = IDENTITY
        for matrix in matrices:
            result = mul(result, matrix)
        return result
    def add(left, right):
        return [[a + b for a, b in zip(i, j)] for i, j in zip(left, right)]
    gates = {}
    for selector, first, tail in product(range(2), repeat=3):
        completions = [matrix_product(ordinary[c] for c in packet(selector, aux, first, tail)) for aux in range(2)]
        gates[selector, first, tail] = add(*completions)
    edges = {}
    for a, b, x, y in product(range(2), repeat=4):
        edges[a, b, x, y] = add(mul(gates[a, 1-x, y], gates[b, x, 1-y]),
                                mul(gates[a, x, 1-y], gates[b, 1-x, y]))
    rewards = [add(ordinary[1], ordinary[t]) for t in range(2)]
    wiring = mgg_edges(3)
    words = ((0, 0, 1), (0, 1, 1))
    masses = [0, 0]
    for sel in product(range(2), repeat=9):
        suffix = [rewards[t] for t in sel]
        for u, v in wiring:
            suffix.extend((ordinary[int(not sel[u] or sel[v])], ordinary[int(not sel[v] or sel[u])]))
        suffix.append(probe[sel[0]])
        common = matrix_product(suffix)
        for j, x in enumerate(words):
            pins = [ordinary[int(sel[i] or not x[i])] for i in range(3)]
            pairs = [edges[sel[3+2*i], sel[4+2*i], x[i], x[(i+1) % 3]] for i in range(3)]
            masses[j] += trace_chain(pins + pairs + [common])
    ratio = Fraction(masses[1], masses[0])
    lam = Fraction(15 * A + 3, 15 * A + 5)
    assert lam < ratio < 1
    return float(ratio)


if __name__ == "__main__":
    print(f"Verified all {check_slots()} internal slot involutions.")
    print(f"Verified {check_physical_pairs()} exact transfer ratios with 16 Margulis selectors and shuffled physical wiring.")
    print(f"Verified five wall-count laws, the passive product and an intermediate field on {check_orientation_fibers()} equal-wall words.")
    print(f"Fully summed three-site ring: the two-wall words 011 and 001 have odds {marginalized_three_site_ratio():.10f}.")
