"""Exhaust literal warmed scopes, pin tables, four cold charts and their native counts."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from check_ordinary_pairs_in_warm_syndrome_preparation import star_rows
from cold_samples_on_mixed_warm_stars import COLD, ColdMixedPhases, MixedSheet
from fusing_crossing_xors_in_warm_loss_records import FusedRecordDecoder
from ordinary_pairs_in_warm_syndrome_preparation import Star, attach_private_rows, mixed_clauses
from sampling_cold_native_xor_phases import components_of, set_mask
from uniform_xor_packet_failures import image_words


def literal_masks(clauses):
    return [(sum(1 << (abs(v)-1) for v in row), sum(1 << (-v-1) for v in row if v < 0))
            for row in clauses]


def spin_bits(names, word):
    return sum(((word >> (v-1)) & 1) << i for i, v in enumerate(names))


def literal_sheet():
    native, pairs = star_rows()
    native += [(1, 16, 17), (6, 17, 18)]
    frames = (([1, 3, 0, 7, 2, 5], 0), ([3, 7, 2, 1, 4, 5], 0b101 << 6))
    conditions = ({}, {4: 0, 9: 1, 15: 1}, {4: 1, 5: 1, 14: 0, 15: 1})
    terms = fibers = completions = 0
    rng = Random(1719)
    for corners, signs in frames:
        clauses = mixed_clauses(native, pairs, signs, dict(enumerate(corners)))
        rng.shuffle(clauses)
        warm = FusedRecordDecoder(clauses, allow_touching_pairs=True)
        assert warm.certified and len(warm.touching_pairs) == 1
        masks = literal_masks(clauses)
        base = MixedSheet(clauses)
        sums = [defaultdict(Counter) for _ in conditions]
        pins = [(set_mask(v-1 for v in c), set_mask(v-1 for v, b in c.items() if b))
                for c in conditions]
        for word in range(1 << 18):
            x = spin_bits(base.names, word)
            energy = sum((word & s) == a for s, a in masks)
            for grouped, (pin_mask, pin_value) in zip(sums, pins):
                if (word & pin_mask) == pin_value:
                    grouped[x][energy] += 1
                    terms += 1
        for restrictions, grouped in zip(conditions, sums):
            sheet = MixedSheet(clauses, leaf_pins=restrictions)
            for x, counts in grouped.items():
                assert min(counts) == sheet.core_score(x)[0]
                assert counts[min(counts)] == sheet.minimum_count(x)
                for t in (Q(1, 2), COLD):
                    assert sum(num * t**v for v, num in counts.items()) == sheet.weight(x, t)
                    fibers += 1
            for _ in range(5):
                x = rng.randrange(1 << len(sheet.names))
                word = sheet.complete(x, rng)
                assert all(word[v-1] == b for v, b in restrictions.items())
                assert spin_bits(sheet.names, sum(b << i for i, b in enumerate(word))) == x
                completions += 1
    return terms, fibers, completions


def dense_fixture():
    # Finite, expanding core. Rows entirely on the nine protected core sites are the star.
    motif = ((1, 6, 11), (1, 7, 12), (2, 6, 13), (3, 8, 11))
    protected = set().union(*map(set, motif))
    core = motif + tuple(row for row in product(range(1, 6), range(6, 11), range(11, 16))
                         if not set(row) <= protected and not row[0] == row[1]-5 == row[2]-10)
    return core, attach_private_rows(core, [Star(0, (1, 2, 3), (7, 13, 3), core[0])], len(core)//16)


def expansion(sheet, chart, core, image):
    arm_masks = [set_mask(v-1 for v in row) for row in core[1:4]]
    host_mask = set_mask(leaf.host-1 for leaf in sheet.leaves)
    full = direct = None
    representatives = 0
    for x, s in enumerate(image):
        d = min((x ^ g).bit_count() for g in chart.gauges)
        if d == 0:
            assert s == 0
            continue
        ratio = Q(s.bit_count(), d)
        full = min(full, ratio) if full is not None else ratio
        if d == x.bit_count():
            price = ((s >> 4).bit_count() - (s & 1) - sum(bool(x & a) for a in arm_masks)
                     - (x & host_mask).bit_count())
            ratio = Q(price, d)
            direct = min(direct, ratio) if direct is not None else ratio
            representatives += 1
    assert full == Q(40, 7) and direct == Q(29, 7)
    return representatives, full, direct


def dense_charts():
    core, (rows, pairs) = dense_fixture()
    n = 15
    image = image_words(core, n)
    origin = 0b101001101011100
    signs = image[origin] | (0b101101 << len(core))
    rng = Random(30071)
    counts = draws = decompositions = 0
    result = []
    for wrong_center, pins in ((0, {}), (1, {}), (1, {16: 1, 17: 0, 19: 1, 22: 0, 23: 1})):
        forbidden = {}
        for j, (arm, leaf) in enumerate(pairs):
            # Forbid the corner opposite the planted arm parity on the first two arms.
            planted = spin_bits(rows[arm], origin)
            forbidden[arm] = planted ^ (1 if j < 2 else 3)
            forbidden[leaf] = (3 + 3*j) % 8
        clauses = mixed_clauses(rows, pairs, signs ^ wrong_center, forbidden)
        rng.shuffle(clauses)
        sheet = MixedSheet(clauses, leaf_pins=pins)
        chart = ColdMixedPhases(sheet)
        assert len(clauses) == 406 and len(sheet.names) == n and len(sheet.leaves) == 6
        report = expansion(sheet, chart, core, image)
        assert origin in chart.centers and len(set(chart.scales)) > 1
        leaf_terms = {}
        for x in range(1 << n):
            # Compare the implementation to the literal signed rows, contracting each leaf locally.
            leaf_code = sum(((x >> (leaf.host-1)) & 1) << j
                            for j, leaf in enumerate(sheet.leaves))
            if leaf_code not in leaf_terms:
                options = []
                for j, leaf in enumerate(sheet.leaves):
                    row = next(i for i in range(len(core), len(rows)) if rows[i][0] == leaf.host)
                    group = [clause for clause in clauses if set(map(abs, clause)) == set(rows[row])]
                    host = (leaf_code >> j) & 1
                    costs = []
                    for state in sheet.options[j]:
                        bits = {leaf.host: host, leaf.ends[0]: state & 1, leaf.ends[1]: state >> 1}
                        costs.append(sum(all(bits[abs(v)] == int(v < 0) for v in clause)
                                         for clause in group))
                    options.append((min(costs), costs.count(min(costs)),
                                    sum(COLD**v for v in costs)))
                leaf_terms[leaf_code] = (sum(o[0] for o in options), prod(o[1] for o in options),
                                         prod(o[2] for o in options))
        histogram = Counter()
        optimum = len(clauses)
        minimizers = 0
        base = [sheet.core_score(c) for c in chart.centers]
        for x in range(1 << n):
            syndrome = image[x] ^ (signs & ((1 << len(core))-1)) ^ wrong_center
            energy = (syndrome >> 4).bit_count() + (syndrome & 1)
            energy += sum(spin_bits(core[j], x) == forbidden[j] for j in range(1, 4))
            leaf_code = sum(((x >> (leaf.host-1)) & 1) << j for j, leaf in enumerate(sheet.leaves))
            extra, ways, _ = leaf_terms[leaf_code]
            score = sheet.core_score(x)
            assert score[0] == energy + extra and sheet.minimum_count(x) == ways
            histogram[energy, leaf_code, score] += 1
            if score[0] < optimum:
                optimum, minimizers = score[0], 0
            if score[0] == optimum:
                minimizers += ways
            label = chart.centers.index(chart.nearest(x))
            c = chart.centers[label]
            components = components_of(x ^ c, sheet.ports)
            deltas = [tuple(p-q for p, q in zip(sheet.core_score(c ^ set_mask(comp)), base[label]))
                      for comp in components]
            assert all(p + sum(term[i] for term in deltas) == score[i]
                       for i, p in enumerate(base[label]))
            assert score[0] - base[label][0] >= (x ^ c).bit_count()
            decompositions += 1
        absolute = sum(mult * COLD**energy * leaf_terms[leaf_code][2]
                       for (energy, leaf_code, score), mult in histogram.items())
        assert (optimum, minimizers) == chart.minimum()
        for eps in (Q(1, 128), Q(1, 1 << 33)):
            lo, hi = chart.partition_interval(eps)
            assert lo <= absolute <= hi <= (1+eps)*lo
            counts += 1
        masks = literal_masks(clauses)
        for _ in range(8):
            bits = chart.draw(rng)
            assert all(bits[v-1] == b for v, b in pins.items())
            word = set_mask(i for i, b in enumerate(bits) if b)
            core_word = word & ((1 << n)-1)
            energy = sum((word & support) == corner for support, corner in masks)
            assert energy == sheet.core_score(core_word)[0] == optimum
            draws += 1
        result.append((optimum, minimizers))
    assert result[0][0] == 0 and result[1][0] == 1
    return report, result, decompositions, counts, draws


def growth_budget():
    # The e in the union estimate is replaced by the rational upper bound 11/4.
    assert Q(11, 4)**16 * Q(15, 8)**9 / 64**8 < Q(1, 10000)
    assert Q(14, 3) - 1 - Q(8 * 64, 1024) > 1
    assert (Q(4, 3))**3 * COLD**2 < Q(1, 1 << 384)
    for n in range(3, 600, 3):
        for k in (0, n//1024, n//6):
            r = 8*n
            if 48*k <= r:
                assert 64*k < 4*(r + r//16) - 18*k
    return 199


if __name__ == "__main__":
    print("warm-certified literal pin terms, temperature fibers and private completions", literal_sheet(), flush=True)
    print("expansion, minima, core decompositions, full counts and draws", dense_charts(), flush=True)
    print("growth and native promise budgets", growth_budget())
