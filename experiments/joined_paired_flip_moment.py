"""Check reverse-moment witnesses for the two Metropolis flips on joined expanders."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import log2

from regional_dynamics_barrier import cut
from sampler_local_views import joined_edges


def split_law(energies, odds, start, region, held):
    law = {start: Fraction(1)}
    for mask in (region ^ held, held):
        updated = defaultdict(Fraction)
        for x, mass in law.items():
            y = x ^ mask
            accept = odds ** max(0, energies[y] - energies[x])
            updated[y] += mass * accept
            if accept < 1:
                updated[x] += mass * (1 - accept)
        law = updated
    assert sum(law.values()) == 1
    return law


def small_moments():
    # Two four-site tori. The control uses the exact active and passive source
    # weights, then applies a bounded source tilt to test the envelope transfer.
    m, n = 4, 8
    words = range(1 << n)
    edges = joined_edges(2)
    energies = [cut(x, edges) for x in words]
    full = (1 << n) - 1
    half = (1 << m) - 1
    witness = full ^ (1 << 1) ^ (1 << (m + 1))
    assert energies[witness] <= 16
    event = [x for x in words if x.bit_count() >= m
             and (x & half) not in (0, half) and (x >> m) not in (0, half)]
    results = []
    for penalty in (Fraction(1, 2**96), Fraction(1, 8), Fraction(1, 3), Fraction(3, 4)):
        odds = 2 * penalty / (1 + penalty**2)
        weights = [odds**e for e in energies]
        total = sum(weights)
        passive = [penalty**x.bit_count() / (1 + penalty)**n for x in words]
        assert sum(passive) == 1
        active_event = sum(weights[x] for x in event) / total
        floor = odds**9 / (1 + odds**9)
        assert active_event >= Fraction(1, 2) - 4 * (1 - floor)**m

        published = split_law(energies, odds, 0, half << m, 1 << (m + 1))
        assert full not in published
        variants = [split_law(energies, odds, start, half << offset, 1 << (offset + site))
                    for start, offset, site in product((0, full), (0, m), (1, 2, 3))]
        mixed = {x: sum(law.get(x, 0) for law in variants) / len(variants)
                 for x in set().union(*variants)}
        assert sum(mixed.values()) == 1 and not set(event).intersection(mixed)
        assert witness in event and witness not in mixed
        ideal = [w + ((1 + penalty) / 2)**n * penalty**x.bit_count()
                 for x, w in enumerate(weights)]
        for distortion in (False, True):
            tilt = [1 + Fraction((x ^ 11).bit_count() % 5, 16) if distortion else 1
                    for x in words]
            span = max(tilt) / Fraction(min(tilt))
            normalizer = sum(mass * factor for mass, factor in zip(ideal, tilt))
            physical = [mass * factor / normalizer for mass, factor in zip(ideal, tilt)]
            denominator = span * sum(ideal)
            assert sum(physical[x] for x in event) >= (total / denominator) * active_event
            for active, missing in ((published, full), (mixed, witness)):
                q = [(p + active.get(x, 0)) / 2 for x, p in enumerate(passive)]
                assert q[missing] == passive[missing] / 2 and sum(q) == 1
                moment = sum(p*p / value for p, value in zip(physical, q))
                lower = 2 * (weights[missing] / denominator)**2 / passive[missing]
                upper = 2 / min(passive)
                assert lower <= physical[missing]**2 / q[missing] <= moment <= upper
                results.append((penalty, distortion, missing, log2(moment)))
    return results


def original_controls():
    overhead = Fraction(40501, 40000)
    assert overhead**32 * (1 + Fraction(1, 2**42))**2 < 2
    for side in (64, 128):
        m = side**2
        n = 2*m
        # Site 1 in each torus avoids the inter-region matching.
        zeros = {1, m + 1}
        edges = joined_edges(side)
        energy = sum((i in zeros) != (j in zeros) for i, j in edges)
        assert energy <= 16
        assert 96*(n-34) - n >= 94*n
        yield n, energy


if __name__ == "__main__":
    results = small_moments()
    print(f"Verified {len(results)} exact lower and upper moment comparisons on 256 source words.")
    for penalty, distorted, word, value in results:
        if penalty == Fraction(1, 8) and not distorted:
            print(f"Penalty 1/8, missing word {word:08b}: log2 source moment {value:.6f}.")
    for n, energy in original_controls():
        print(f"{n} source sites: the two-defect word has cut {energy}; the 94n exponent passes.")
