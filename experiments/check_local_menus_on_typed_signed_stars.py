"""Exact bank prices, sparse slot switches and local non-signalling list tests."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from acquiring_words_on_typed_two_site_exteriors import ExteriorComponents, TypedTwoSiteExteriors, loss
from check_acquiring_words_on_typed_two_site_exteriors import planted_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from undiluted_two_site_projection_hosts import disjoint_slots, scaffold_distances, undiluted_host
from mixed_nae_rounding_at_the_original_clause_cutoff import tri_bad_interval


def bank_minimum(n, p, q):
    def tails(rate):
        masses = [comb(n, i)*rate**i*(1-rate)**(n-i) for i in range(n+1)]
        return [sum(masses[i:]) for i in range(1, n+1)]
    return sum(a*b for a, b in zip(tails(p), tails(q)))


def conditioned_bank(k, m):
    total = F(0)
    for a, b in product(range(k+1), repeat=2):
        n = a+b
        excess = sum((j-b)*comb(n, j)*m**j*(1-m)**(n-j) for j in range(b+1, n+1))
        total += F(comb(k, a)*comb(k, b), 4**k)*(a*m-excess)
    return total


def constants():
    bank = bank_minimum(13, F(1, 4), F(1, 4))
    assert bank == F(2683546742268379, 2**50)
    checked = 0
    for k in (13, 14):
        for j in range(129):
            m = F(j, 256)
            value = bank_minimum(k, m/2, (1-m)/2)
            assert value >= 2*m*bank
            checked += 1
    for k, m in product((2, 6, 8, 15), (F(0), F(1, 8), F(127, 512), F(1, 2), F(3, 4))):
        assert conditioned_bank(k, m) == bank_minimum(k, m/2, (1-m)/2)
    layers = 2**25
    eps = F(1, 8192)
    # Four words per core, two pools of N cores. Absolute martingale increments <=2 and 1.
    exponent = F(60**2*layers, 2*5*60)*eps**2
    assert exponent == 3 > 4*F(7, 10)
    assert 4*exponent > 8*F(7, 10)
    half_error = F(1, 65536)
    named = bank_minimum(15, F(1, 4)-half_error, F(1, 4)-half_error)/30-eps
    m = F(127, 512)
    minimum = sum(bank_minimum(k, m/2, (1-m)/2) for k in (6, 8))/60-eps
    t = 3*(F(1, 4)-eps)
    scaffold = F(1, 2*layers)
    assert named-scaffold > F(3, 32)+F(24, 10**6)
    assert minimum-scaffold > F(2583, 100000) > F(1, 111)
    f = (tri_bad_interval(12)[0]+F(1, 4))/3
    margin = f*(t-3*scaffold)+F(47, 48)*(minimum-scaffold)-F(3, 32)
    assert margin > F(15, 1000)
    assert (F(1, 4)+2*eps+scaffold)/8 < F(313, 10000)
    print(f"{checked} exact binomial bounds and 20 conditional convexity identities, local word {float(named-scaffold):.11f}, "
          f"best local-list loss lower {float(minimum-scaffold):.11f}, certificate excess {float(margin):.11f}")


def check_literal_banks():
    # Each of the four slots of a fixed toy pivot receives an independent uniform component.
    # Integrating its other corner bit must reproduce the binomial bank law.
    n = 2
    controls = 0
    for errors, h, kind in product(product(range(4), repeat=n), (0, 1), (0, 1)):
        total = Counter()
        for addresses in product(range(n), repeat=4):
            for unused in product((0, 1), repeat=4):
                counts = [0, 0]
                for i, (c, u) in enumerate(zip(addresses, unused)):
                    sign = int(i >= 2)
                    tested = 1 ^ h ^ sign
                    critical = ((errors[c] >> kind & 1) == tested and
                                (errors[c] >> (1-kind) & 1) == u)
                    counts[sign] += int(critical)
                total[min(counts)] += 1
                controls += 1
        frac = F(sum(x >> kind & 1 for x in errors), n)
        mean = bank_minimum(2, frac/2, (1-frac)/2)
        assert sum(k*v for k, v in total.items())/F(sum(total.values())) == mean
    print(f"{controls:,} literal pivot contact and corner configurations")


def switch_controls(rng):
    # Reassign exactly two contacts in a single slot. The unused coins stay at pivot addresses.
    n = 4
    cases = 0
    for kind in (0, 1):
        for _ in range(12):
            slots = [rng.sample(range(n), n) for _ in range(4)]
            before = tuple(tuple(row) for row in slots)
            a, b = rng.sample(range(n), 2)
            col = rng.randrange(4)
            slots[col][a], slots[col][b] = slots[col][b], slots[col][a]
            after = tuple(tuple(row) for row in slots)
            t = rng.choices(range(4), k=n)
            hs = rng.choices((0, 1), k=n)
            coins = [[rng.randrange(2) for _ in range(n)] for _ in range(4)]
            def values(matching, word):
                cost = critical = 0
                for p in range(n):
                    counts = [0, 0]
                    for i in range(4):
                        c = matching[i][p]
                        s = int(i >= 2)
                        target = (t[c] >> kind & 1) ^ hs[p] ^ s ^ 1
                        hit = ((word[c] >> kind & 1) == target and
                               (word[c] >> (1-kind) & 1) == coins[i][p])
                        counts[s] += hit
                    cost += min(counts)
                    critical += sum(counts)
                return cost, critical
            for word in product(range(4), repeat=n):
                left = values(before, word)
                right = values(after, word)
                assert all(abs(x-y) <= 2 for x, y in zip(left, right))
                cases += 1
    print(f"{cases:,} whole-word slot switch price comparisons")


def observation(t, h, coin, r, sign):
    return (((t >> r & 1) ^ h ^ sign ^ 1) << r) | (coin << (1-r))


def nonsignalling_controls():
    # Two spatially disjoint inputs use a PR box. Its outputs XOR to the product of the questions.
    # Signs and latent words come from the literal planted two-site channel.
    worlds = overlaps = 0
    for r, s, t, u in product((0, 1), repeat=4):
        counts = Counter()
        for x, y in product(range(4), repeat=2):
            for h, k, i, j, ax in product((0, 1), repeat=5):
                f = observation(x, h, i, r, s)
                g = observation(y, k, j, t, u)
                ay = ax ^ ((f & 1)*(g & 1))
                first, second = (f ^ ax), (g ^ ay)
                for phase in range(4):
                    counts[phase, x ^ phase == first, y ^ phase == second] += 1
                worlds += 1
        for phase in range(4):
            assert counts[phase, True, True] == 32
            assert counts[phase, True, False] == counts[phase, False, True] == 96
            assert counts[phase, False, False] == 288
    for s, u in product((0, 1), repeat=2):
        common = Counter()
        for x, y in product(range(4), repeat=2):
            for h, i, j in product((0, 1), repeat=3):
                f = observation(x, h, i, 0, s)
                g = observation(y, h, j, 0, u)
                # Omit the projected first bit and zero at the other coordinate.
                a, b = (f & 1) ^ 1 ^ s, (g & 1) ^ 1 ^ u
                common[x == a, y == b] += 1
                overlaps += 1
        assert common[True, True] == sum(common.values())//8
    print(f"{worlds:,} no-signalling two-device records and {overlaps} records with a shared pivot")


def quantum_advice_control():
    # The projector on one maximally entangled pair attains the generic density comparison.
    tested = 0
    for d in (2, 4, 8):
        for bits in product((-1, 0, 1), repeat=d):
            bell_form = F(sum(bits)**2, d)
            fixed_form = F(sum(x*x for x in bits), d*d)
            assert bell_form <= d*d*fixed_form
            if all(x == 1 for x in bits):
                assert bell_form == d*d*fixed_form
            tested += 1
    return tested


def repaired_hosts_and_native(rng):
    trials = switches = 0
    for n in (41, 53, 77):
        for count in (6, 8, 14, 18):
            for _ in range(6):
                columns, used = disjoint_slots(n, count, rng)
                assert all(sorted(col) == list(range(n)) for col in columns)
                assert all(len(set(row)) == count for row in zip(*columns))
                switches += used
                trials += 1
    assert [scaffold_distances(bits) for bits in (2, 3, 4, 5)] == [3, 5, 7, 9]
    n = 64
    stars, repairs = undiluted_host(n, 1, rng, scaffold_bits=4)
    rows = planted_rows(2*n, stars, rng, leaves=False)
    model = ExteriorComponents(rows)
    problem = TypedTwoSiteExteriors(model)
    assert set(map(len, model.by_component.values())) == {26, 34} and not problem.leaves
    assert repairs and problem.witness()[0] == 0
    rng_menus = {c: rng.sample(list(product((0, 1), repeat=2)), 3) for c in model.sites}
    cost, word = problem.witness(rng_menus)
    assert cost == loss(rows, word) <= F(problem.corner_maxima(), 8)
    print(f"{trials} disjoint slot systems, {switches:,} repairs; finite unmarked restricted score {cost}/{len(rows)}")
    native = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, _ = transformed([row for block in blocks for row in block], rng)
        source, style, mapping = recover_printed_junctions(received)
        model = ExteriorComponents(source)
        problem = TypedTwoSiteExteriors(model)
        score, projected = problem.witness()
        physical = _physical_word(received, source, style, mapping, projected, score)
        assert score == loss(received, physical) == 0
        # Fix the received exterior bits to one public word and optimize every pivot and private bit.
        zero = {v: int(mapping[v] < 0) for sites in model.sites.values() for v in sites}
        raw = optimal_word(model.rows, zero)
        actual = loss(model.rows, raw)
        basic = _physical_word(received, source, style, mapping, raw, actual)
        assert loss(received, basic) == actual
        native.append((len(received), score, actual))
    print(f"unmarked native rows and projected/fixed-exterior losses {native}, cutoff {3*len(rows)/32:g}")


if __name__ == "__main__":
    constants()
    check_literal_banks()
    switch_controls(Random(381733))
    nonsignalling_controls()
    print(f"{quantum_advice_control():,} finite quantum-advice quadratic forms")
    repaired_hosts_and_native(Random(841011))
