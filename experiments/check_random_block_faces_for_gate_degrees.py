"""Exact trial probabilities, coordinate certificates and native Boolean gate controls."""

from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from random_block_faces_for_gate_degrees import GateBlockFaces, block_difference, coordinate_face
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def truth_face(table, vary, base):
    return sum((-1)**((vary ^ x).bit_count())*((table >> (base | x)) & 1)
               for x in range(8) if x & vary == x)


def exact_three_site_laws():
    comparisons = masses = calls = 0
    for degree in (1, 2):
        for truth in range(256):
            law = GateBlockFaces(3, [((0, 1, 2), truth)], degree)
            m = degree+1
            color_count = 1 << law.color_bits
            weights = [color_count] + [len(range(j, color_count, m)) for j in range(m)]
            hits = dict.fromkeys((0, 2, 3, 4, 5, 6), 0)
            observed = 0
            total = 0
            for assignment in product(range(m+1), repeat=3):
                blocks = tuple(sum(1 << i for i, a in enumerate(assignment) if a == c)
                               for c in range(1, m+1))
                diff, = law.differences(blocks)
                assert diff == block_difference(lambda x: truth >> x & 1, blocks)
                observed = gcd(observed, diff)
                weight = prod(weights[a] for a in assignment)
                for modulus in hits:
                    if (diff % modulus if modulus else diff):
                        hits[modulus] += weight
                total += weight
                calls += 1
            assert total == (2*color_count)**3
            face_gcd = gcd(*(truth_face(truth, vary, base) for base, vary in product(range(8), repeat=2)
                             if not base & vary and vary.bit_count() == m))
            assert observed == face_gcd
            for modulus, mass in hits.items():
                if (observed % modulus if modulus else observed):
                    assert Fraction(mass, total) >= law.hit_floor()
                else:
                    assert mass == 0
                masses += 1
            comparisons += 1
    return comparisons, masses, calls


def chains_and_witnesses():
    n = 257
    xor = [((0, 1), 6)]
    for j in range(2, n):
        xor.append(((n+len(xor)-1, j), 6))
    law = GateBlockFaces(n, xor, 1)
    estimates = 0
    for seed in (211, 311, 411):
        result = law.estimate(8, Random(seed))
        assert result.modulus == 2 and result.trials == law.trial_bound(8)
        for modulus in (0, 3, 4, 9):
            gate, face = law.witness(result, modulus)
            bits = tuple(1 << i for i in range(n) if face.vary >> i & 1)
            assert len(bits) == 2 and not face.base & face.vary
            assert block_difference(lambda x: law.evaluate(x)[gate], bits, face.base) == face.difference
            assert face.difference in (2, -2)
        estimates += 1

    # Both initial blocks have odd size. Shrinking requires many bisections
    # while retaining the two-bit obstruction on the final 257-input parity.
    blocks = ((1 << 127)-1, ((1 << 129)-1) << 127)
    final_parity = lambda x: law.evaluate(x)[-1]
    face = coordinate_face(final_parity, blocks, 3)
    assert face.vary.bit_count() == 2 and abs(face.difference) == 2
    assert final_parity((1 << n)-1) == 1
    # A nonsingleton block may only reject after one of its halves was fixed to one.
    cubic = lambda x: int(x & 7 == 7)
    rooted = coordinate_face(cubic, (3, 4), 2)
    assert rooted.base in (1, 2) and rooted.vary | rooted.base == 7 and rooted.difference == 1

    # The first one-gate bank passes exactly characteristic three. The second
    # passes powers two and four, with the next power excluded.
    odd_prime = (1 << 0) | (1 << 3) | (1 << 5)
    parity = sum(1 << w for w in range(8) if w.bit_count() % 2)
    for truth, expected in ((odd_prime, 3), (parity, 4)):
        small = GateBlockFaces(3, [((0, 1, 2), truth)], 2)
        result = small.estimate(12, Random(4201))
        assert result.modulus == expected
        _, face = small.witness(result, expected+1)
        assert face.vary == 7 and abs(face.difference) == expected
        estimates += 1

    # Unused, duplicate and nullary inputs do not require any trials here.
    trivial = GateBlockFaces(900, [((), 1), ((0, 0), 6)], 1)
    assert trivial.estimate(20, Random(9)).trials == 0
    return estimates, law.trial_bound(8), (face.vary, face.difference)


def native_cases():
    rows = [(1, -2, 3), (-1, 2, -3)]
    source = literal_masks(rows)
    checks = faces = 0
    for decorated, anchor in product((False, True), (0, 1)):
        _, names, packets = print_native(rows, decorated)
        physical = [clause for packet in packets for clause in packet]
        masks = literal_masks(physical)
        sections = [lift_word(rows, word, decorated, anchor, False) for word in range(8)]
        for word, section in enumerate(sections):
            assert loss(masks, section) == loss(source, word)
            checks += len(physical)
        # Take the literal truth table of each named site on this section.
        gates = [((0, 1, 2), sum(((section >> j) & 1) << word for word, section in enumerate(sections)))
                 for j in range(names)]
        section_law = GateBlockFaces(3, gates, 2)
        assert section_law.estimate(5, Random(1607)).modulus == 0
        assert all(section_law.evaluate(w)[3:] == [s >> j & 1 for j in range(names)]
                   for w, s in enumerate(sections))
        for clause in physical:
            ports = tuple(3+abs(lit)-1 for lit in clause)
            forbidden = sum((lit < 0) << j for j, lit in enumerate(clause))
            gates.append((ports, 1 << forbidden))
        law = GateBlockFaces(3, gates, 2)
        estimate = law.estimate(12, Random(3021))
        assert estimate.modulus == 1
        gate, face = law.witness(estimate, 2)
        row = gate-3-names
        literal = literal_masks([physical[row]])
        assert row >= 0 and face.vary == 7 and face.base == 0 and abs(face.difference) == 1
        assert face.difference == block_difference(lambda w: loss(literal, sections[w]), (1, 2, 4))
        faces += 1
    return checks, faces


if __name__ == "__main__":
    print("three-site spectra, exact probability bounds and thinned blocks", exact_three_site_laws(), flush=True)
    print("wide and prime-power estimates, wide trial bound and final face", chains_and_witnesses(), flush=True)
    print("literal native section rows and actual gate obstructions", native_cases(), flush=True)
