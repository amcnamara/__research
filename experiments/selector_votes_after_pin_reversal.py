"""Check the microscopic vote margins, last-ring probability, and selector cuts."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial

from native_loss_after_pin_reversal import exponent
from sampler_cut_mixtures import mgg_edges


THETA = F(341, 342) ** 2
EARLY = (F(1, 8), F(2, 3))
LATE = (F(999, 1000), F(1))


def mean(q):
    return F(2, 3) * q * (1 - F(6, 5) * q)


def offsets(q):
    both = q**2 * (1 - THETA**2)
    single = q * (1 - q) * (1 - THETA)
    return (F(17, 15) * both + F(4, 3) * single,
            F(13, 15) * both + F(8, 3) * single)


def minimum_quadratic(f, endpoints):
    left, right = endpoints
    constant = f(F(0))
    linear = (f(F(1)) - f(F(-1))) / 2
    square = f(F(1)) - linear - constant
    values = [f(left), f(right)]
    if square > 0:
        vertex = -linear / (2 * square)
        if left < vertex < right:
            values.append(f(vertex))
    return min(values)


def check_envelopes():
    counts = 0
    for q in (*EARLY, *LATE, F(0), F(1, 2), F(5, 6)):
        ref = low = high = 0
        for left, right in product(range(2), repeat=2):
            refreshed = left + right
            p = q**refreshed * (1 - q)**(2 - refreshed)
            colors = [(F(1, 5), F(2, 5), F(2, 5)) if left else (1, 0, 0),
                      (F(1, 3),) * 3 if right else (1, 0, 0)]
            for u, v in product(range(3), repeat=2):
                h = exponent(u, v)
                mass = p * colors[0][u] * colors[1][v]
                certain = THETA**refreshed
                ref += mass * h
                low += mass * (certain*h - (1 - certain))
                high += mass * (certain*h + (1 - certain))
                counts += 1
        assert ref == mean(q) and offsets(q) == (high - ref, ref - low)
    for k in range(2):
        def bias(q):
            return offsets(q)[k]

        assert minimum_quadratic(lambda q: mean(q) - bias(q) - F(1, 125), EARLY) > 0
        assert minimum_quadratic(lambda q: 4*mean(q) - 26*bias(q) - F(24, 200) - F(2, 125),
                                 EARLY) > F(1, 100)
        assert minimum_quadratic(lambda q: -bias(q), LATE) > -F(19, 1000) + F(1, 180)
    assert minimum_quadratic(lambda q: -mean(q), LATE) > F(33, 250)
    return counts


def work_false(t, role, raw, gate, reward):
    rows = [t == 0 and reward == 1]
    if role == "pin":
        rows.append(t == 0 and raw == 1)
    if role == "clause":
        for host, first_negated in product(range(2), repeat=2):
            rows.append((t, 1 - raw, gate) == (host, first_negated, 1 - (host & first_negated)))
    return {i for i, false in enumerate(rows) if false}


def check_votes():
    # Count the literal changes separately before applying a bundle inequality.
    checks = 0
    for d in (4, 6, 8):
        for neighbors in product(range(2), repeat=d):
            n_ones = sum(neighbors)
            if 2*n_ones == d:
                continue
            majority = int(2*n_ones > d)
            for role, raw, gate, reward in product(("pin", "clause", "unused"), range(2), range(2), range(2)):
                def failed(t):
                    equal = {(j, t) for j, neighbor in enumerate(neighbors) if t != neighbor}
                    return equal, work_false(t, role, raw, gate, reward)

                equal_m, work_m = failed(majority)
                equal_o, work_o = failed(1 - majority)
                more, fewer = len(equal_o - equal_m), len(equal_m - equal_o)
                assert more - fewer >= 2 and more + fewer == d
                assert max(len(work_m), len(work_o)) <= 2
                for q in EARLY:
                    h = mean(q)
                    b = max(offsets(q))
                    eq, work = b + F(1, 200), b + F(1, 125)
                    eq_gain = more*(h-eq) - fewer*(h+eq)
                    work_gain = len(work_o - work_m)*(h-work) - len(work_m - work_o)*(h+work)
                    assert eq_gain > 0 and 3*eq_gain + work_gain > F(1, 100)
                gain = F(33, 250)*(more-fewer) - F(19, 1000)*(more+fewer)
                margin = 3*gain + F(1, 10)*len(work_o-work_m) - F(4, 25)*len(work_m-work_o)
                assert gain > 0 and margin >= F(2, 125)
                checks += 1
    return checks


def last_ring_integral():
    lo, hi = F(1, 3), F(7, 8)
    value = 0
    for zeros in range(5, 9):
        # Independently enumerate the contributing safe subsets.
        for _ in combinations(range(8), zeros):
            for degree in range(9-zeros):
                power = zeros + degree - 1
                value += F((-1)**degree * comb(8-zeros, degree), power) * (hi**power-lo**power)
    assert value == F(3553404751, 4586471424)
    assert F(99, 100)*value > F(765, 1000)
    assert F(764, 1000)*(1 - F(1, 300)) > F(19, 25)
    assert F(19, 25)*(lo - F(1, 384)) > F(1, 4)
    assert F(19, 25)/384 > F(1, 512) and F(19, 25)/20 > F(3, 80)
    # exp(1) > 2.7 from its defining series. The log-odds base exceeds exp(1/342).
    e_lo = sum(F(1, factorial(k)) for k in range(7))
    assert e_lo > F(27, 10)
    assert 32/e_lo**12 + 10/e_lo**10 + 1/e_lo**9 < F(1, 100)
    assert F(338000*3, 80000) > 12 and F(338000, 31250) > 10 and F(338000, 34200) > 9
    assert F(2, 125*342) > F(1, 21600)
    return value


def check_selector_graphs():
    sites = cuts = ties = 0
    for side in range(3, 65):
        neighbors = [[] for _ in range(side**2)]
        cut = 0
        for u, v in mgg_edges(side):
            neighbors[u].append(v)
            neighbors[v].append(u)
            cut += (u % side < side//2) != (v % side < side//2)
        assert cut == 4*(side//2)*(side-side//2)
        cuts += 1
        regular = 0
        for u, adjacent in enumerate(neighbors):
            i, j = divmod(u, side)
            assert 4 <= len(adjacent) <= 8 and len(adjacent) % 2 == 0
            generic_x = len({v % side for v in (0, 2*j, -2*j, 2*j+1, -2*j-1)}) == 5
            generic_y = len({v % side for v in (0, 2*i, -2*i, 2*i+1, -2*i-1)}) == 5
            assert (len(set(adjacent)) == 8) == (generic_x and generic_y)
            regular += len(set(adjacent)) == 8
            if side % 2 == 0:
                disagree = sum((v//side) % 2 != i % 2 for v in adjacent)
                assert disagree == 2
                tied = 2*disagree == len(adjacent)
                assert tied == (2*i % side == 2*j % side == 0)
                ties += tied
            sites += 1
        assert side**2 - regular <= 80*side
    return sites, cuts, ties


if __name__ == "__main__":
    means = check_envelopes()
    votes = check_votes()
    integral = last_ring_integral()
    vertices, cuts, ties = check_selector_graphs()
    print(f"Verified {means:,} endpoint cases, {votes:,} literal strict votes and last-ring integral {integral}.")
    print(f"Checked {vertices:,} selector neighborhoods, {cuts} half cuts and {ties} even-side stripe ties.")
