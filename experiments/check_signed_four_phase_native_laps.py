"""Independent native, threshold-transfer and phase-prefactor checks with signed helpers."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_walls_on_three_frustrated_triangle_laps import layout
from four_phase_native_triangle_laps import FourPhaseLaps, PhaseGas, SIGNED_RATE, SIGNED_VACANCY_WIDTH
from four_phase_threshold_counts import phase_counts
from signed_helper_lap_orbits import SignedHelperLapOrbits, literal_scores
from walls_on_three_frustrated_triangle_laps import PATTERNS, joint_loss


def aligned_corners(n, orientation):
    """Make the alternating private bits of a chosen (possibly odd) lap triple hit every retained corner."""
    bits = [1 ^ (i % 2) ^ orientation[i//n] for i in range(3*n)]
    return tuple((bits[i], bits[(i+1) % (3*n)]) for i in range(3*n))


def signing_controls(order, corners, rng):
    law = FourPhaseLaps(order, helper_corners=corners)
    actual, closed, scale = literal_scores(SignedHelperLapOrbits(order, corners, law.t))
    masses = {mode: phase_counts(law, mode) for mode in ("open", "closed", "printed")}
    for mode, table in (("printed", actual), ("closed", closed)):
        assert sum(masses[mode].values())*law.unit == sum(table)*scale*law.integer_scale
    empty_hits = [law.exponents(*law.packed([8*p]*law.n), "open")[1] for p in range(4)]
    assert 2*min(empty_hits) <= law.length-6
    # Two pinned, signed checks include a lap start, its old predecessor, and a pinned name.
    pins = {0: 0, law.n-1: 1}
    records = {0: 1}
    pinned_masses = {mode: Counter() for mode in masses}
    histogram = {mode: Counter() for mode in masses}
    pinned_words = 0
    for b, h, p in law.enumerate_words():
        record = tuple(((b >> i) & 1) ^ (i%2) for i in law.positions[0])
        pinned = record == PATTERNS[1] and all(((h >> i) & 1) == bit for i, bit in pins.items())
        for mode in masses:
            exponents = law.exponents(b, h, mode)
            histogram[mode][p, exponents] += 1
            if pinned:
                pinned_masses[mode][p] += law.integer_weight(*exponents)
        pinned_words += pinned
    for mode, table in masses.items():
        direct = Counter()
        for (p, exponents), count in histogram[mode].items():
            direct[p] += count*law.integer_weight(*exponents)
        assert direct == Counter(table)
        assert pinned_masses[mode] == Counter(phase_counts(law, mode, records, pins))
    for p in range(4):
        gas = PhaseGas(law, p)
        strict = 1+sum(gas.component_mass(frozenset({v})) for v in range(law.n))
        assert strict*law.empty_weights[p]*8*law.integer_scale == masses["open"][p]
    assert sum(masses["open"].values()) >= 8*sum(law.empty_weights)*law.integer_scale
    residual = masses["open"][None]//8
    ranks = law.residual_envelope*law.integer_scale
    assert ranks.denominator == 1 and residual <= ranks
    assert law.residual_at(residual-1) is not None and law.residual_at(residual) is None
    assert (law.residual_envelope.numerator > 1) == (min(empty_hits) > 0)

    full_atoms = 0
    for _ in range(96):
        b, h = law.packed([rng.randrange(32) for _ in range(law.n)])
        word = law.complete(b, h, rng)
        hits = extra = 0
        for transfer, pair in zip(law.literal.transfers, corners):
            packet = transfer.packet
            hit = (word[packet.left], word[packet.right]) == pair
            hits += hit
            extra += hit and not word[packet.helpers[0]]
        prob = law.t**extra / ((1 << (2*law.length+1-hits))*(1+law.t)**hits)
        assert law.unit*law.weight(b, h, "printed")*prob == law.t**direct_loss(law.literal.clauses, word)
        full_atoms += 1
    return tuple(empty_hits), pinned_words, full_atoms


def distortion_controls(order):
    n = len(order)//3
    rng = Random(7658)
    corners = tuple((rng.randrange(2), rng.randrange(2)) for _ in order)
    law = FourPhaseLaps(order, helper_corners=corners)
    hit_at_base = [law.exponents(*law.packed([8*p]*n), "open")[1] for p in range(4)]
    checks = 0
    for b, h, p in law.enumerate_words(canonical=True):
        z = b ^ law.alternating
        w = ((z ^ law.previous(z, False)) & ~law.starts).bit_count()
        energy, hits = law.exponents(b, h, "open")
        k = (energy-w)//2
        flags = h ^ b ^ law.mask
        for phase in range(4):
            mismatch = z ^ law.packed([8*phase]*n)[0] ^ law.alternating
            d = sum(any((mismatch >> i) & 1 for i in sites) for sites in law.positions)
            s = sum(any(((mismatch | flags) >> i) & 1 for i in sites) for sites in law.positions)
            if d <= n//2:
                assert d <= 7*w and s <= 8*w+k
                gain = max(0, hit_at_base[phase]-hits)
                assert gain <= 4*d+2*w+2*k and 128*w+256*k-gain >= 12*s
                checks += 1
    return checks


def signed_draws():
    rng = Random(53821)
    result = []
    for n, orientation, count in ((4, (1,1,0), 3), (4, (0,0,0), 2), (12, (1,1,1), 3), (24, (1,1,1), 1)):
        order = layout(n, 811+n)
        law = FourPhaseLaps(order, helper_corners=aligned_corners(n, orientation))
        sampler = law.prepare_sampler()
        for _ in range(count):
            word = sampler(rng)
            b = h = extra = 0
            for i, transfer in enumerate(law.literal.transfers):
                p = transfer.packet
                u, v = p.edge
                b |= (word[u] ^ word[v]) << i
                h |= word[p.left] << i
                extra += (word[p.left], word[p.right]) == law.helper_corners[i] and not word[p.helpers[0]]
            assert len(word) == 11*n+1 and joint_loss(b,h,3*n)+extra == direct_loss(law.literal.clauses, word)
        hits = tuple(law.exponents(*law.packed([8*p]*n), "open")[1] for p in range(4))
        result.append((51*n, hits, count))
    return result


def constants():
    assert 7*SIGNED_RATE < F(1, 8) and SIGNED_VACANCY_WIDTH < F(1, 1 << 30)
    assert (21*F(11, 4))**8 < 2**47
    for n in range(4, 28, 4):
        terms = (F(1, 1 << (89*((n+16)//17))), F(1, 1 << (245*((n+33)//34))),
                 F(1 << (3*n//2), 1 << (119*((n+15)//16))))
        assert 32*sum(terms) <= F(1, 32**n)
    assert 48**(17*256) < 2**(28*(4*256-17))
    assert 2*SIGNED_RATE/(1-72*SIGNED_RATE) == F(31, 932) < F(1, 30)


def preference_transfer():
    rng = Random(18367)
    t = F(1, 1 << 256)
    q = (1+t)/2
    checks = 0
    for n in (4, 24, 128):
        order = layout(n, 279+n)
        for p, phase in enumerate(PATTERNS):
            corners = list(aligned_corners(n, tuple(1-x for x in phase)))
            for i in range(3*n):
                if i % n in (0, n-1):
                    corners[i] = rng.randrange(2), rng.randrange(2)
            law = FourPhaseLaps(order, helper_corners=corners)
            assert law.empty_weights == tuple(1 if j==p else q**(2*(n-2)) for j in range(4))
            b, h = law.packed([8*p]*n)
            assert law.weight(b,h,"printed") >= t*q**6
            checks += 1
    for n in (512, 10000):
        wrong = 8*(3*F(1, 3**(n-2))*(1 << ((n+31)//32)) + F(1, 32**n))
        assert wrong/(t*q**6) < F(1, 1 << n)
        if n == 10000:
            large_support = 8*F(1,1 << (n//5))
            assert (wrong+large_support)/(t*q**6) < F(1,1 << ((n+5)//6))
    return checks


if __name__ == "__main__":
    constants()
    order = layout(4, 73)
    rng = Random(951)
    profiles = [((0,1),)*12, aligned_corners(4, (0,0,0)), tuple((rng.randrange(2),rng.randrange(2)) for _ in order)]
    print("Signed strict/threshold sector comparisons in three modes, baseline hit counts, pins and atoms",
          [signing_controls(order, mask, rng) for mask in profiles])
    print("Canonical word and near-phase labeled distortion checks", distortion_controls(order))
    print("Complete signed native draws at the original cold strength", signed_draws())
    print("Prescribed phase optima with signed seams and growing transfer bounds", preference_transfer())
