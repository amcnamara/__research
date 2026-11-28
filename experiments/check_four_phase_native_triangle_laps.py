"""Literal charge, phase partition, majority ownership, and omitted-join comparisons."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_walls_on_three_frustrated_triangle_laps import layout
from four_phase_native_triangle_laps import FourPhaseLaps
from joint_parity_messages_for_clause_windows import BlockWindowLaw
from walls_on_three_frustrated_triangle_laps import joint_loss, private_weight


def exact_chart_sums():
    law = FourPhaseLaps(layout(4, 73))
    archive = {mode: Counter() for mode in ("open", "closed", "printed")}
    slots = range(law.length)
    counts = Counter()
    for b, h, p in law.enumerate_words():
        opened = law.exponents(b, h, "open")
        closed = law.exponents(b, h, "closed")
        printed = law.exponents(b, h, "printed")
        assert printed[0] == 2*joint_loss(b, h, law.length)-3*law.length
        assert opened[0] <= printed[0] <= opened[0]+6
        assert opened[1] <= printed[1] <= opened[1]+6
        for mode, exponents in (("open", opened), ("closed", closed), ("printed", printed)):
            archive[mode][p, exponents] += 1
        counts[p] += 1
    assert sum(counts.values()) == 32**law.n and counts[None] > 0
    totals = {}
    for mode, histogram in archive.items():
        sectors = Counter()
        for (p, exponents), count in histogram.items():
            sectors[p] += count*law.integer_weight(*exponents)
        totals[mode] = sectors
    for mode in ("printed", "closed"):
        score, scale = private_weight(law.order, closed_laps=mode == "closed")
        actual = sum(map(score, range(1 << law.length)))*scale
        assert F(sum(totals[mode].values()), law.integer_scale)*law.unit == actual
    assert actual > 0
    assert F(sum(totals["printed"].values()), law.integer_scale)*law.unit == BlockWindowLaw(law.literal).full_mass()
    canonical = Counter()
    for b, h, p in law.enumerate_words(canonical=True):
        canonical[p] += law.integer_weight(*law.exponents(b, h, "open"))
    assert all(8*canonical[p] == total for p, total in totals["open"].items())
    assert F(canonical[None], law.integer_scale) <= F(1, 32**law.n)

    rng = Random(743)
    literal_checks = 0
    for _ in range(192):
        labels = tuple(rng.randrange(32) for _ in range(law.n))
        b, h = law.packed(labels)
        word = law.complete(b, h, rng)
        assert set(word) == {abs(v) for row in law.literal.clauses for v in row}
        extra = sum(not (word[t.packet.left] or word[t.packet.right] or word[t.packet.helpers[0]])
                    for t in law.literal.transfers)
        zero = sum(not ((h >> i) & 1 or (h >> ((i+1) % law.length)) & 1) for i in slots)
        conditional = law.t**extra / ((1 << (law.length+1)) * 2**(law.length-zero)*(1+law.t)**zero)
        assert law.unit*law.weight(b, h, "printed")*conditional == law.t**direct_loss(law.literal.clauses, word)
        literal_checks += 1
    basis = lambda mode: [totals[mode][p].bit_length()-law.integer_scale.bit_length() for p in (0,1,2,3,None)]
    return sum(counts.values()), len(canonical), literal_checks, {m: basis(m) for m in totals}


def small_set_controls():
    results = []
    for n in (4, 8):
        law = FourPhaseLaps(layout(n, 861+n))
        minimum = [3*n]*(n//2+1)
        diffuse = 3*n
        for records in product(range(4), repeat=n):
            z = sum(law.full_labels[v][8*p][0] for v, p in enumerate(records))
            w = ((z ^ law.previous(z, False)) & ~law.starts).bit_count()
            for p in range(4):
                size = n-records.count(p)
                if 0 < size <= n//2:
                    minimum[size] = min(minimum[size], w)
                    assert 8*w >= size
            if 2*max(map(records.count, range(4))) <= n:
                diffuse = min(diffuse, w)
                assert 16*w >= n
        results.append((n, minimum[1:], diffuse))
    return results


if __name__ == "__main__":
    print("Complete joint pairs, sectors, absolute microscopic atom checks and log2 phase floors", exact_chart_sums())
    print("Internal walls by number of changed names and least diffuse wall count", small_set_controls())
