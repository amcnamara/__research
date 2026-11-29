"""Exact local transports, fourth-power interval certificates and physical end-to-end draws."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_sat_loss_at_five_row_junctions import print_native
from near_optimal_binary_words_on_signed_sources import stitch_copies
from reverse_cutoff_transport_on_fano_blocks import (
    GOOD, IMPERFECT, LEFT_ORDER, ONE, RIGHT_ORDER, SINGLE, ZERO, ZERO_SIDE, ReverseFanoTransport,
    arrival, disintegrate, dyadic_ratio, policies, singleton_policy, small_ratio, sublevel, symmetries)


MEAN = F(21, 16)
COUNTS = (4, 15, 12, 1)


def statistics(weights):
    mass = sum(weights)
    mean = sum(k*v for k, v in enumerate(weights))/mass
    variance = sum((k-mean)**2*v for k, v in enumerate(weights))/mass
    return mean, variance


def distances(cells, y):
    counts = [F(0)]*4
    for x, mass in cells.items():
        counts[(x ^ y).bit_count()] += mass
    return counts


def local_controls():
    assert len(symmetries()) == 168
    groups = [((LEFT_ORDER, ZERO, ONE), ((1, 3, 1, 0), (0, 0, 10, 1))),
              ((RIGHT_ORDER, ZERO, ONE), ((3, 9, 1, 0), (0, 0, 11, 1))),
              ((LEFT_ORDER, SINGLE, ONE), ((1, 3, 1, 0), (0, 0, 6, 1)))]
    for (order, first, other), (forced, ties) in groups:
        count = Counter()
        for x in sublevel(order):
            d = min((x ^ z).bit_count() for z in GOOD)
            a = any((x ^ z).bit_count() == d for z in first)
            b = any((x ^ z).bit_count() == d for z in other)
            assert a or b
            count[d, a, b] += 1
        assert tuple(count[d, True, False] for d in range(4)) == forced
        assert tuple(count[d, True, True] for d in range(4)) == ties
        assert tuple(sum(count[k, a, b] for a, b in product((False, True), repeat=2))
                     for k in range(4)) == COUNTS
    atoms = 0
    for b in (0, 1):
        for policy in policies(b):
            costs = Counter()
            for y, cells in policy.joint.items():
                for x, mass in cells.items():
                    d = (x ^ y).bit_count()
                    assert d == min((x ^ z).bit_count() for z in GOOD) and mass > 0
                    costs[d] += mass
                    atoms += 1
                if cells and (b == 0 or policy is policies(1)[0]):
                    mean, variance = statistics(distances(cells, y))
                    assert mean == MEAN and variance >= F(2, 5)
            assert [32*costs[d] for d in range(4)] == list(COUNTS)
    for p in (F(27, 100), F(8, 25)):
        c = [1, 3, 32*p-4, 0]
        a = [v-w for v, w in zip(COUNTS, c)]
        for table in (a, c):
            mean, variance = statistics(table)
            assert F(6, 5) <= mean <= F(61, 40) and variance >= F(2, 5)
    for y in ZERO:
        policy = singleton_policy(y)
        assert policy.mass[y] == F(5, 27)
        for v in (y, *ONE):
            assert statistics(distances(policy.joint[v], v))[0] == MEAN
    assert arrival().mass[0] == F(9, 32)
    assert {arrival().mass[y] for y in GOOD} == {F(23, 224)}
    assert all(sum(row.get(x, 0) for row in arrival().joint.values()) == F(1, 128)
               for x in range(128))
    return atoms


def physical_intervals():
    checks = 0
    for dec, (low, high) in [(False, (F(258, 1000), F(262, 1000))),
                             (True, (F(237, 1000), F(243, 1000)))]:
        lower = ReverseFanoTransport(5, dec, 1, "preferred").target
        upper = ReverseFanoTransport(5, dec, 1).target
        dense_lo, dense_hi = upper.bounds(80)
        sparse_lo, _ = lower.bounds(80)
        for anchor in range(2):
            small = sparse_lo.suffix[4][anchor]
            large = dense_hi.suffix[4][anchor]
            assert low <= dyadic_ratio(small[1], large[0])
            assert dyadic_ratio(large[1], small[0]) <= high
        # Divide out the same preferred unstitched row product per block.  Every
        # other row product is smaller, so k=1 and the preferred-only matrix
        # enclose all k>=1 after this normalization.
        best = dense_lo.cell[GOOD[0], (GOOD[0] >> 2) & 1]
        for x in set(range(128))-set(GOOD):
            energy = dense_hi.cell[x, (x >> 2) & 1]
            assert dyadic_ratio(energy, best) < 1
        h = upper.h
        actual = ReverseFanoTransport(5, dec)
        smaller, larger = actual.target.bounds(96)
        assert actual.has_arrival_room
        stabilizer = [p for p in symmetries() if p[4] == 4 and p[69] == 69]
        assert len(stabilizer) == 8
        assert [{p[y] for p in stabilizer} for y in (58, 83, 29)] == [set(SINGLE), {83, 105}, set(ONE)]
        for x, b in product(range(128), range(2)):
            assert all(actual.target.counts[x, b] == actual.target.counts[p[x], b] for p in stabilizer)
        assert low*dyadic_ratio(smaller.matrix[1][0], larger.matrix[0][0]) >= F(1, 2)
        for b in (0, 1):
            assert small_ratio(larger.cell[0, b], smaller.cell[58, 0], 500, True) < F(h[0], h[1]*(1 << 100))
            for x in IMPERFECT:
                assert small_ratio(larger.cell[x, b], smaller.cell[0, b], 150, True) < F(1, 1 << 100)
        for r in (low, (low+high)/2, high):
            rare, single = F(h[0], h[1]), F(h[2], h[3])
            p = (single-rare)/(single-rare+4*(r-rare))
            assert F(27, 100) < p < F(8, 25)
            for b in (0, 1):
                w = preferred_weights(h, r, b)
                _, _, components = disintegrate(w, b)
                assert all(v >= 0 for _, v in components)
                for y in GOOD:
                    assert sum(v*pol.mass[y] for pol, v in components) == w[y]
                    checks += 1
    return checks


def preferred_weights(h, ratio, next_bit):
    w = [F(0)]*128
    for y in GOOD:
        if y in ONE:
            w[y] = ratio if next_bit else ratio*F(h[2], h[1])
        elif next_bit:
            w[y] = F(h[2], h[3]) if y == 58 else F(h[0], h[1])
        else:
            w[y] = F(1)
    return w


def all_atom_controls():
    f = [min(F(min((x ^ y).bit_count() for y in GOOD)), x.bit_count()-F(2, 3))
         for x in range(128)]
    atoms = marginals = 0
    for ratio, b, sign in product((F(6, 25), F(13, 50)), range(2), (-1, 1)):
        h = (1, 1800, 4800, 10400)
        w = preferred_weights(h, ratio, b)
        w[0] = F(1, 1 << 30)
        # Vary the rare weights in both directions under the actual stabilizer
        # of the old line and its distinguished port, including all 120 words.
        for x in IMPERFECT:
            level = x.bit_count()+sign*(x & 69).bit_count()
            w[x] = F(12+level, 1 << 65)*(ratio if x & 4 else 1)
        volume, _, components = disintegrate(w, b)
        assert volume > 0 and all(v >= 0 for _, v in components)
        y_marginal, x_marginal = Counter(), Counter()
        cost = 0
        for y in (0, *GOOD):
            for x in range(128):
                retained = (volume-128*(w[x] if x in IMPERFECT else 0))*arrival().joint[y].get(x, 0)
                joint = retained+sum(v*pol.joint.get(y, {}).get(x, 0) for pol, v in components)
                assert joint >= 0
                if joint:
                    d = (x ^ y).bit_count()
                    assert f[x]-f[y] == d
                    x_marginal[x] += joint
                    y_marginal[y] += joint
                    cost += d*joint
                    atoms += 1
        for x in IMPERFECT:
            x_marginal[x] += w[x]
            y_marginal[x] += w[x]
        assert [y_marginal[x] for x in range(128)] == w
        for x in range(128):
            source = volume/128+sum(v*sum(row.get(x, 0) for row in pol.joint.values())
                                    for pol, v in components)
            assert x_marginal[x] == source
        assert cost == MEAN*sum(w)-sum(v*u for v, u in zip(w, f))
        marginals += 256
    return atoms, marginals


def cap_constants():
    # The compensated reverse cost telescopes on each individual path.
    kernel = ((F(3, 5), F(2, 5)), (F(1, 3), F(2, 3)))
    h = (MEAN-F(1, 700), MEAN+F(1, 500))
    stationary = (5*h[0]+6*h[1])/11
    g = (0, (h[1]-h[0])/(kernel[0][1]+kernel[1][0]))
    kg = [sum(x*y for x, y in zip(row, g)) for row in kernel]
    paths = 0
    for path in product(range(2), repeat=9):
        centered = sum(h[b]-stationary for b in path[:-1])
        noise = sum(g[a]-kg[b] for b, a in zip(path, path[1:]))
        assert centered == noise+g[path[0]]-g[path[-1]]
        paths += 1
    assert F(97, 64)-F(6, 5)+F(24, 1 << 20000) < F(8, 25)
    assert F(8, 25)**2/8+8*F(3**32, 1 << 20000) < F(1, 64)
    assert (F(97, 64)+F(3, 1000)-MEAN)/F(19, 50) < F(5, 9)
    assert F(4*50, 19) < 11 < 16
    return paths


def two_step_moments():
    # Use rational thermal controls near the original four entries. Each path
    # consists solely of good target words, so every over-cap candidate has
    # at least one nonpreferred block and misses the full target support.
    entries = radii = 0
    for h in ((1, 1800, 4800, 10400), (1, 3600, 9600, 25600)):
        weight = {}
        for b in (0, 1):
            _, _, components = disintegrate(preferred_weights(h, F(1, 4), b), b)
            total = sum(v for _, v in components)
            for y in GOOD:
                cells = defaultdict(F)
                for pol, w in components:
                    for x, mass in pol.joint[y].items():
                        cells[x] += w*mass/total
                weight[b, y] = cells
        for anchor in range(2):
            native, delivered = {}, [defaultdict(F) for _ in range(7)]
            for y, z in product(GOOD, repeat=2):
                first = weight[anchor, z]
                second = weight[(z >> 2) & 1, y]
                mass = sum(first.values())*sum(second.values())
                native[y, z] = mass
                first_cost, second_cost = distances(first, z), distances(second, y)
                distance_mass = Counter()
                for d, e in product(range(4), repeat=2):
                    distance_mass[d+e] += first_cost[d]*second_cost[e]
                running = 0
                for cap in range(7):
                    running += distance_mass[cap]
                    delivered[cap][y, z] = running
                    assert 0 < running <= mass
                    entries += 1
            assert sum(native.values()) == 1
            costs = [sum(p*p/proposal[y] for y, p in native.items()) for proposal in delivered]
            assert costs[-1] == 1 and all(a > b for a, b in zip(costs, costs[1:]))
            tail = [F(v, 32) for v in COUNTS]
            for cap, value in enumerate(costs):
                hit = sum(a*b for i, a in enumerate(tail) for j, b in enumerate(tail) if i+j <= cap)
                assert sum(delivered[cap].values()) == hit and value >= 1/hit
                radii += 1
    return entries, radii


def complete_draws():
    rng = Random(27084)
    cells = printed = budgets = forced = 0
    for dec in (False, True):
        reg = ReverseFanoTransport(129, dec)
        for anchor, b, y in product(range(2), range(2), (0, *GOOD)):
            x = reg.ordinary_candidate(6, anchor, b, y, rng)
            if y:
                assert (x ^ y).bit_count() == min((x ^ z).bit_count() for z in GOOD)
            else:
                assert x in ZERO_SIDE
            forced += 1
        for _ in range(12):
            candidate, target = reg.coupled_blocks(rng)
            assert len(candidate) == len(target) == 129
            for i in range(4, len(target)):
                if target[i] in GOOD:
                    d = (candidate[i] ^ target[i]).bit_count()
                    assert d == min((candidate[i] ^ z).bit_count() for z in GOOD)
            cells += len(target)
        for cap in (0, 120, 169, 175, 220, 903):
            seed = rng.getrandbits(64)
            candidate, target = reg.coupled_blocks(Random(seed))
            reported = reg.sample_blocks(cap, Random(seed))
            d = sum((x ^ y).bit_count() for x, y in zip(candidate, target))
            assert reported == (target if d <= cap else candidate)
            budgets += 1
        small = ReverseFanoTransport(7, dec, repetitions=16)
        assert reg.has_arrival_room and small.has_arrival_room
        rows = stitch_copies(small.target.base*16, 7)
        anchor, end, native = print_native(rows, dec)
        for cap in (0, 10, 49):
            seed = rng.getrandbits(64)
            y = small.sample_blocks(cap, Random(seed))
            full = small.sample_full(cap, Random(seed))
            assert set(full) == set(range(1, end+1)) and anchor == 50
            raw = [sum(full[7*i+j+1] << j for j in range(7)) for i in range(7)]
            assert raw == y
            for row, block in zip(rows, native):
                truth = sum(full[abs(v)] ^ (v < 0) for v in row)
                assert direct_loss(block, full) >= (truth == 0)
                printed += 1
    return cells, budgets, forced, printed


if __name__ == "__main__":
    print("Conjugated nearest-word atoms and seven-word physical marginals",
          local_controls(), physical_intervals())
    print("Exact two-step atom/cap masses and full second moments", two_step_moments())
    print("Tight transferred pairs and complete source/target marginals", all_atom_controls())
    print("Compensated path identities", cap_constants())
    print("Registered cells, hard caps, forced labels and completely printed source rows", complete_draws())
