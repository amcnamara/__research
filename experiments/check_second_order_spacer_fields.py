"""Check local Taylor coefficients by color transfer, positive gases and full finite physical rings."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_uniform_neutral_grid_join import NativeRailTransfer
from interior_selector_marginal import IDENTITY, bridge, mul, private
from second_order_spacer_fields import (PAIR_LINEAR, PAIR_QUADRATIC, SPACED_QUADRATIC, left_law,
                                       local_change, local_remainder, log_coefficients)


BITS = (0, 1)


def matrix_coefficients(truths):
    """Multiply the literal reduced (constant + linear) color matrices through degree two."""
    zero = [[0]*3 for _ in range(3)]
    poly = [IDENTITY, zero, zero]
    for truth in truths:
        q = left_law(truth)
        flat = [[v]*3 for v in q]
        slope = [[q[i]*(int(i == j) if truth else F(1, 3)) for j in range(3)] for i in range(3)]
        updated = [mul(m, flat) for m in poly]
        for j in (1, 2):
            grad = mul(poly[j-1], slope)
            updated[j] = [[x+y for x, y in zip(row, diff)] for row, diff in zip(updated[j], grad)]
        poly = updated
    base, first, second = (sum(m[i][i] for i in range(3)) for m in poly)
    assert base == 1
    return first, second-first**2/2


def color_checks():
    count = 0
    for n in range(3, 8):
        for word in product(BITS, repeat=n):
            assert matrix_coefficients(word) == log_coefficients(word)
            count += 1
    for a, b in product(BITS, repeat=2):
        assert local_change(a, b, 1) == tuple(x*(1-a)*(1-b) for x in (F(2, 21325), F(581064, 90951125)))
        assert local_change(a, b, 2) == (0, F(12, 533125)*(1-a)*(1-b))
    return count


def induced_gases(rng):
    """Check the order-two deletion formula against exact sums on induced positive hosts."""
    cases = 0
    for n in range(3, 8):
        for style in range(3):
            ns = [set() for _ in range(n)]
            for u in range(n):
                for v in range(u):
                    if u == v+1 or style == 1 and u == n-1 and v == 0 or style == 2 and rng.randrange(2):
                        ns[u].add(v)
                        ns[v].add(u)
            rates = [F(rng.choice((1, 2, 3)), 512) for _ in ns]
            zeta = max(sum(rates[i] for i in ns[v] | {v}) for v in range(n))
            assert zeta <= F(1, 16)
            subsets = [frozenset(v for v in range(n) if mask >> v & 1) for mask in range(1 << n)]
            activities = {}
            weight = {}
            for vertices in subsets:
                support = set(vertices)
                result = F(1)
                while support:
                    root = min(support)
                    stack = [root]
                    cell = {root}
                    for v in stack:
                        for u in (ns[v] & support)-cell:
                            cell.add(u)
                            stack.append(u)
                    key = frozenset(cell)
                    if key not in activities:
                        w = F(rng.randrange(8), 7)
                        for v in cell:
                            w *= rates[v]
                        activities[key] = w
                    result *= activities[key]
                    support -= cell
                weight[vertices] = result
            part = {h: sum(w for c, w in weight.items() if c <= h) for h in subsets}
            for sites in subsets:
                for v in sites:
                    a = part[sites]/part[sites-{v}]-1
                    w = activities[frozenset({v})]
                    second = w-w*w/2+sum(activities[frozenset({v, u})]-w*activities[frozenset({u})]
                                           for u in ns[v] & sites)
                    low, high = a-a*a/2, a-a*a/2+a**3/3
                    assert second-64*rates[v]*zeta**2 <= low <= high <= second+64*rates[v]*zeta**2
                    cases += 1
    return cases


class SpacedTransfer(NativeRailTransfer):
    def __init__(self, selectors):
        super().__init__(selectors)
        connector = [[v//3 for v in row] for row in bridge(1)]
        letter = [mul(private(truth), connector) for truth in BITS]
        s, t = selectors
        left, right = letter[int(not s or t)], letter[int(s or not t)]
        for truth, control in enumerate(letter):
            for marked in BITS:
                block = (control, left, control, right, left, right) if marked else (control, left, right)*2
                result = IDENTITY
                for m in block:
                    result = mul(result, m)
                self.control[bool(marked), truth] = result


def physical_transfer():
    masses = {(where, x): 0 for where in (-1, 0, 1) for x in BITS}
    for selectors in product(BITS, repeat=2):
        path = SpacedTransfer(selectors)
        for where, x in masses:
            word = x+2*(1-x)
            masses[where, x] += path.mass(word, 2, {where})
    baseline = F(masses[-1, 1], masses[-1, 0])
    changes = [F(masses[j, 1], masses[j, 0])/baseline-1 for j in BITS]
    assert changes[0] > 0 > changes[1]
    return len(masses), changes


if __name__ == "__main__":
    print("exact cyclic color Taylor coefficients", color_checks(), flush=True)
    print("first and second adjacent and spaced gains", PAIR_LINEAR, PAIR_QUADRATIC, SPACED_QUADRATIC, flush=True)
    print("induced positive gas deletions", induced_gases(Random(77374)), flush=True)
    theta, zeta, delta, error = local_remainder(200000, 190, 190)
    assert zeta < F(1, 16) and 6*error < SPACED_QUADRATIC*theta**2/8
    print("certified local error / (second-order field*theta^2) below 2^-1000",
          6*error*2**1000 < SPACED_QUADRATIC*theta**2, flush=True)
    count, changes = physical_transfer()
    print("full two-rail cyclic masses and relative orientation-odds changes", count, *map(float, changes), flush=True)
