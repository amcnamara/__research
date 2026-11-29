"""Test the two planted comparisons, untouched active banks and genuinely inconsistent odd rows."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_local_menus_on_typed_signed_stars import bank_minimum
from check_sat_loss_at_five_row_junctions import print_native
from check_signed_shore_witnesses_on_growing_components import four_by_four_stars
from check_unconditioned_three_occurrence_native_sources import transformed
from conditional_implication_moments import solve_gf2
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss
from overlapping_matching_error_patches import dependencies, indices
from projecting_signed_pivots_onto_a_shore_of_the_exterior import native_shore_word


def double_plant(template, rng):
    pivots = sorted({abs(p) for p, _, _ in template})
    unseen = sorted({abs(v) for _, _, v in template})
    tested = sorted({abs(v) for _, v, _ in template})
    h = {v: rng.randrange(2) for v in pivots}
    k = {v: i % 2 for i, v in enumerate(pivots)}
    t = {v: rng.randrange(2) for v in tested}
    d = {v: rng.randrange(2) for v in tested}
    u = {v: rng.randrange(2) for v in unseen}
    rows = []
    for p, left, right in template:
        a, b = abs(left), abs(right)
        f = 1 ^ h[abs(p)] ^ (p < 0) ^ t[a]
        g = u[b] ^ d[a] ^ k[abs(p)]
        rows.append((p, (-1)**f*a, (-1)**g*b))
    projected = h | t | dict.fromkeys(unseen, 0)
    honest = {p: h[p] ^ k[p] for p in h} | {a: t[a] ^ d[a] for a in t} | u
    return rows, projected, honest


def signed_odd(row):
    return sum(1 << abs(a) for a in row), 1 ^ (sum(a < 0 for a in row) % 2)


def odd_failures(rows, word):
    return sum(sum(word[abs(v)] ^ (v < 0) for v in row) % 2 == 0 for row in rows)


def inject_contradictions(rows, honest):
    masks = [signed_odd(row)[0] for row in rows]
    used = 0
    result = rows.copy()
    cycles = []
    for check in sorted(dependencies(masks), key=int.bit_count):
        if check & used:
            continue
        support = tuple(indices(check))
        inactive = [i for i in support if honest[abs(rows[i][0])] != (rows[i][0] < 0)]
        if not inactive:
            continue
        used |= check
        i = inactive[0]
        p, a, b = result[i]
        result[i] = p, a, -b
        cycles.append(support)
    for support in cycles:
        mask = charge = 0
        for i in support:
            v, rhs = signed_odd(result[i])
            mask ^= v
            charge ^= rhs
        assert mask == 0 and charge == 1
    return result, cycles


def neighbor_prices():
    # Each of four tested sites has degree four. All eight untested sites have degree two.
    neighbors = [(i, (i+1) % 4) for i in range(4) for _ in range(2)]
    hist = {}
    direct = 0
    for a, d in product(range(16), repeat=2):
        counts = [Counter(((a >> i) & 1, (d >> i) & 1) for i in edge) for edge in neighbors]
        twice_a = sum(abs(c[1, z]-c[0, z]) for c in counts for z in (0, 1))
        twice_d = sum(abs(sum(c[i, 1]-c[i, 0] for i in (0, 1))) for c in counts)
        hist[a, d] = twice_a, twice_d
        for other in range(256):
            observed = Counter()
            for j, c in enumerate(counts):
                for (bit, label), number in c.items():
                    observed[bit, label ^ ((other >> j) & 1)] += number
            assert max(abs(observed[i, k]-4) for i, k in product((0, 1), repeat=2))*4 <= 2*twice_a+twice_d
            direct += 1
    for (a, d), (err_a, err_d) in hist.items():
        for i in range(4):
            assert abs(err_a-hist[a ^ (1 << i), d][0]) <= 8
            assert abs(err_d-hist[a, d ^ (1 << i)][1]) <= 8
    for d in range(16):
        mean = F(sum(hist[a, d][0] for a in range(16)), 16*32)
        assert mean**2 <= F(1, 4)
    return direct


def check_dual_scores():
    checked = 0
    for population in ((0, 1, 2, 3), (0, 0, 0, 2), (1, 2, 1, 1), (2, 3, 2, 0)):
        for h, k in product((0, 1), repeat=2):
            rates = [F(sum((z & 1) == (1 ^ h ^ s) and z//2 == k for z in population), 4)
                     for s in (0, 1)]
            total = 0
            for draws in product(population, repeat=4):
                banks = [0, 0]
                for j, z in enumerate(draws):
                    s = int(j >= 2)
                    banks[s] += (z & 1) == (1 ^ h ^ s) and z//2 == k
                total += min(banks)
                checked += 1
            assert F(total, 256) == bank_minimum(2, *rates)
    return checked


def constants():
    eta = F(1, 2**25)
    theta = eps = eta/16
    delta = F(1, 2**18)
    rate = F(1, 2**37)
    degree = 120*(4*int(1/eps)**2)
    assert degree*eps**2 >= 400 and F(3, degree) <= 40*eta
    assert 2 <= degree*delta**2 and rate < delta**2
    assert 4*delta == F(1, 65536)
    p = F(1, 4)-4*delta
    bound = (1-theta)*(bank_minimum(15, p, p)/30-eps)
    assert bound > F(93896, 10**6) > F(3, 32)
    assert 3**12 > 2**19 and F(3, 32)-F(1, 30)-F(3, degree) > F(1, 20)
    print(f"native local-list floor {float(bound):.11f}, positive all-odd distance fraction {float(theta/8):.11g}")


def complete_signings(rng):
    template, _ = four_by_four_stars(12)
    rows, projected, honest = double_plant(template, rng)
    assert odd_failures(rows, honest) == 0 and solve_gf2(map(signed_odd, rows)) is not None
    rows, cycles = inject_contradictions(rows, honest)
    assert len(cycles) >= 5
    assert loss(rows, projected) == loss(rows, honest) == 0
    assert odd_failures(rows, honest) == len(cycles)
    assert solve_gf2(map(signed_odd, rows)) is None
    active = 0
    for p, a, b in rows:
        if honest[abs(p)] == (p < 0):
            assert (honest[abs(a)] ^ (a < 0)) != (honest[abs(b)] ^ (b < 0))
            active += 1
    assert 2*active == len(rows)
    sizes = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, names = transformed([row for block in blocks for row in block], rng)
        decoded = native_shore_word(received)
        assert decoded is not None and loss(received, decoded) == 0
        lifted = lift_named_word(rows, honest, decorated)
        physical = {abs(names[v]): value ^ (names[v] < 0) for v, value in lifted.items()}
        assert loss(received, physical) == 0
        sizes.append(len(received))
    print(f"{active:,} honest active oppositions, exact minimum odd failures {len(cycles)} "
          f"on {len(rows):,} rows, disjoint dependency lengths {dict(sorted(Counter(map(len, cycles)).items()))}, "
          f"two zero-loss native words on each of {sizes}")


if __name__ == "__main__":
    constants()
    print(f"{neighbor_prices():,} arbitrary untested-shore prices and {check_dual_scores():,} literal bank words")
    complete_signings(Random(473962))
