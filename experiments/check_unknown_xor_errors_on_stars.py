"""Check contracted native weights, arbitrary hidden row signs, and sparse erasure tests."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from affine_product_side_search import solve_rows
from bounded_activity_chart_choice import insertion_ratio
from sampling_cold_native_xor_phases import components_of, set_mask
from sampling_xor_with_unknown_errors_on_stars import StarPhases, sites_of
from signed_pair_summaries_on_affine_sat import clauses_for
from tempering_signed_native_xor import gauges
from uniform_xor_packet_failures import image_words, literal_failures


ETA = F(1, 1 << 256)


def fixture():
    return tuple((1+i, 6+j, 11+k) for i, j, k in product(range(5), repeat=3)
                 if (i and not i == j == k) or (i == 0 and (j-k) % 5 < 2))


def projected_cube():
    scopes = fixture()
    full_image = image_words(scopes, 15)
    flips = gauges(5)
    assert min(F(w.bit_count(), min((x^g).bit_count() for g in flips))
               for x, w in enumerate(full_image) if x not in flips) == 7
    plant = 13371
    star = tuple(j for j, row in enumerate(scopes) if row[0] == 1)
    assert len(star) == 10
    atoms = components = counts = draws = 0
    for bad in ((star[3],), star[3:5], star[::2]):
        errors = set_mask(bad)
        charge = full_image[plant] ^ errors
        literal_failures(scopes, charge, 15)
        chart = StarPhases.from_clauses(clauses_for(scopes, charge), load=2)
        assert chart.pivots == (0,)
        hist = Counter()
        symbolic = []
        for exterior in range(1 << 14):
            _, a, b = next(chart.pivot_costs(exterior))
            off = chart.loss(exterior, chart.off)
            losses = tuple((full_image[2*exterior+j] ^ charge).bit_count() for j in (0, 1))
            assert losses == (off+a, off+b)
            hist.update(losses)
            atoms += 2
            symbolic.append(sum(F(1, 2)**w for w in losses))
        assert chart.minimum() == (min(hist), hist[min(hist)])
        assert chart.minimum() == (len(bad), 8 if len(bad) == 5 else 4)
        for exterior, mass in enumerate(symbolic):
            center = chart.nearest(exterior)
            value = symbolic[center]
            for c in components_of(exterior ^ center, chart.ports):
                value *= symbolic[center ^ set_mask(c)] / symbolic[center]
            assert value == mass
            components += 1
        for eta in (F(1, 1 << 96), ETA):
            native_sum = sum(count * eta**k for k, count in hist.items())
            lo, hi = chart.partition_interval(eta, F(1, 512))
            assert lo <= native_sum <= hi <= F(513, 512)*lo
            counts += 1
            rng = Random(71)
            for _ in range(8):
                native = chart.draw(eta, rng)
                assert chart.native_loss(native) == (full_image[native]^charge).bit_count()
                draws += 1
            for exterior in chart.centers:
                ((_, p),) = chart.pivot_probabilities(eta, exterior)
                for bit, prob in enumerate((1-p, p)):
                    assert chart.word_weight(eta, exterior)*prob == eta**chart.native_loss(2*exterior+bit)
            center = chart.centers[0]
            mode, options = chart.preparation(eta, F(1, 64))
            assert mode == "components"
            remaining = frozenset((0, 5, 10))
            histories = [(remaining, 0, F(1))]
            q = {}
            while histories:
                live, mask, probability = histories.pop()
                if live:
                    histories.extend((rest, mask | set_mask(c), probability*prob)
                                     for c, rest, prob in options(live))
                else:
                    assert mask not in q
                    q[mask] = probability
            exact = {mask: chart.word_weight(eta, center ^ mask) for mask in q}
            total = sum(exact.values())
            assert len(q) == 8 and sum(q.values()) == 1
            for mask, mass in q.items():
                assert F(255, 256)*exact[mask] <= mass*total <= F(257, 256)*exact[mask]
    return atoms, components, counts, draws


def erasure_menu():
    scopes = fixture()
    masks = [set_mask(v-1 for v in s) for s in scopes]
    candidates = [i for i, row in enumerate(scopes) if row[0] == 1]
    tests = 0
    for size in range(4):
        for pool in combinations(candidates, size):
            erased = set(pool)
            for hidden in candidates:
                equations = ((mask, int(j == hidden)) for j, mask in enumerate(masks) if j not in erased)
                answer = solve_rows(equations, 15)
                assert (answer is not None) == (hidden in erased)
                tests += 1
    return tests


def high_degree_ratios():
    n = 80
    ports = tuple(tuple(u for u in range(n) if u != v) for v in range(n))
    one, two = F(1, 1 << 40), F(1, 1 << 82)
    def activity(c):
        return {1: one, 2: two}.get(len(c), F(0))
    def mass(m):
        return 1 + m*one + comb(m, 2)*two
    checks = 0
    for size in (4, 21, 65, 80):
        graph = frozenset(range(size))
        for budget in (0, 1, 2):
            approx = insertion_ratio(ports, activity, graph, 0, budget)
            assert abs(approx - mass(size)/mass(size-1)) <= F(1, 1 << (26+14*budget))
            checks += 1
    return checks


def regular_stars():
    side = 48
    shifts = list(range(24))
    Random(230).shuffle(shifts)
    scopes = tuple((1+i, 1+side+(i+j) % side, 1+2*side+(i+shifts[j]) % side)
                   for i in range(side) for j in range(24))
    assert set(Counter(v for row in scopes for v in row).values()) == {24}
    plant = Random(19).getrandbits(3*side)
    clean = set_mask(j for j, row in enumerate(scopes)
                     if (plant & set_mask(v-1 for v in row)).bit_count() % 2)
    pins = StarPhases.from_clauses(clauses_for(scopes, clean), load=2).pivots
    errors = set_mask(24*p+j for p in pins for j in range(0, 24, 2))
    chart = StarPhases.from_clauses(clauses_for(scopes, clean ^ errors), load=2)
    assert len(pins) == 4 and pins == chart.pivots
    assert max(map(len, chart.ports)) == 115
    assert chart.minimum() == (48, 64)
    weighted = 0
    for c in chart.centers:
        probabilities = list(chart.pivot_probabilities(ETA, c))
        assert all(p == F(1, 2) for _, p in probabilities)
        full = set_mask(chart.outside[j] for j in sites_of(c))
        for bits in product((0, 1), repeat=len(pins)):
            w = full | set_mask(v for v, b in zip(pins, bits) if b)
            assert chart.native_loss(w) == 48
            weighted += 1
    for i in range(len(chart.outside)):
        assert chart.activity(ETA)(frozenset((i,))) <= chart.envelope
    rng = Random(2301)
    for _ in range(6):
        word = chart.draw(ETA, rng)
        assert 0 <= word < (1 << (3*side))
    return 4*len(scopes), len(pins), weighted


if __name__ == "__main__":
    print("Literal native energies, assigned component products, absolute partitions and restored draws",
          projected_cube(), flush=True)
    print("Sparse erasure replies and high-degree ratios", erasure_menu(), high_degree_ratios(), flush=True)
    print("Regular printed clauses, removed stars and reference completions", regular_stars(), flush=True)
