"""Literal radius, exact proposal, source partition and complete native controls."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_reprinting_ordinary_loss_at_binary_rank import profile
from check_sat_loss_at_five_row_junctions import print_native
from check_winding_at_signed_five_row_junctions import conditional_atom
from projective_line_native_profiles import ProjectiveLines
from sampling_signed_projective_line_quartets import ProjectiveQuartetLaw, recover_line_signs
from winding_at_signed_five_row_junctions import COLD, thermal_table


def thermal_identities():
    # Each clause polynomial has degree at most 13, so 53 evaluations certify both quartics.
    coeff = (351, 2268, 5760, 10328, 12311, 12272, 9624, 6528, 3549, 1676, 616, 200, 45, 8)
    for t in range(53):
        for dec in (False, True):
            a, b, c, d = thermal_table(dec, t)
            if dec:
                expected = 16384*(1-t)**4*(1+t)**9*(2*t*t+3*t+3)**3*(2*t**3+3*t*t+8*t+3)**3
            else:
                expected = 64*(1-t)**4*(1+t)*(2*t*t+3*t+3)**3*sum(v*t**i for i, v in enumerate(coeff))
            assert b**3*d - a*c**3 == expected
    for dec in (False, True):
        a, b, c, d = thermal_table(dec, COLD)
        assert (1 << 244) * a*c**3 < b**3*d
    return 106


def radius_and_ties():
    rng = Random(1159)
    cases = ties = 0
    for s in (2, 3, 4, 5, 7):
        g = ProjectiveLines(s)
        correct = g.syndrome(rng.getrandbits(g.points))
        radius = g.order//4-1
        central = [i for i, line in enumerate(g.lines) if 1 in line]
        if s <= 4:
            subsets = (e for k in range(radius+1) for e in combinations(range(len(g.lines)), k))
        else:
            subsets = [central[:radius], central[-radius:]] + [
                rng.sample(range(len(g.lines)), radius) for _ in range(4)]
        for indices in subsets:
            errors = sum(1 << i for i in indices)
            word, actual = recover_line_signs(g, correct ^ errors)
            assert g.syndrome(word) == correct and actual == errors
            cases += 1
        # A tie on a correct line, and an overlapping next-radius ball centered on its star.
        a, b, c = g.lines[central[0]]
        errors = sum(1 << i for i in central[1:radius+1])
        wrong = sum((errors >> g.line_index(a, v) ^ errors >> g.line_index(b, a ^ v)
                     ^ errors >> g.line_index(c, v)) & 1 for v in range(1, g.order) if v not in (a,b,c))
        assert 2*wrong == g.order-4
        ties += 1
        near = sum(1 << i for i in central[:radius+1])
        recovered, errors = recover_line_signs(g, correct ^ near)
        assert g.syndrome(recovered) == correct ^ g.stars[1] and errors.bit_count() == radius
        if s >= 4:
            signs = rng.getrandbits(len(g.lines))
            try:
                recover_line_signs(g, signs)
            except ValueError:
                pass
            else:
                raise AssertionError("deep receiving word unexpectedly decoded")
    return cases, ties


def recognition_controls():
    geometry = ProjectiveLines(4)
    original = set(geometry.lines)
    removed = {(1,2,3), (1,4,5), (2,4,6), (3,5,6)}
    added = {(1,2,4), (1,3,5), (2,3,6), (4,5,6)}
    switched = original.difference(removed) | added
    assert len({pair for line in switched for pair in combinations(line, 2)}) == 105
    rows = [tuple(-v if mask >> j & 1 else v for j, v in enumerate(line))
            for line in switched for mask in (1, 2, 4, 7)]
    try:
        ProjectiveQuartetLaw(rows)
    except ValueError:
        pass
    else:
        raise AssertionError("a nonprojective Steiner table was accepted")
    small = ProjectiveLines(2)
    sparse = [tuple(2*v for v in row) for row in small.raw_rows()]
    model = ProjectiveQuartetLaw(sparse, True, Q(1,2), free_names=(1,3,5))
    reduced = ProjectiveQuartetLaw(sparse, True, Q(1,2))
    assert model.relative_partition(1) == 8*reduced.relative_partition(1)
    word = model.sample_exact(Random(1627))
    assert set(word) == set(range(1, 7+13*len(sparse)+1))
    assert set(model.minimum_word()) == set(word)
    return len(switched), len(word)


def center_prices():
    rng = Random(77)
    checks = 0
    for s in (3, 4, 5, 7):
        g = ProjectiveLines(s)
        radius = g.order//4-1
        for sites in ([i for i, line in enumerate(g.lines) if 1 in line][:radius],
                      rng.sample(range(len(g.lines)), radius)):
            errors = sum(1 << i for i in sites)
            words = (range(1 << g.points) if s <= 4 else
                     [0, 1, 3, 7] + [rng.getrandbits(g.points) for _ in range(512)])
            for word in words:
                center = g.nearest(word)
                support = word ^ g.linear[center]
                j = support.bit_count()
                inc = (g.syndrome(word) ^ errors).bit_count() - radius
                if j == 0:
                    assert inc == 0
                elif j == 1:
                    assert inc == g.order//2-1-2*(errors & g.stars[support.bit_length()]).bit_count() >= 1
                else:
                    assert 12*inc >= g.order*j
                checks += 1
    return checks


class Choices:
    """Script the actual integer-random entry points of one proposal trial."""
    def __init__(self, decisions):
        self.decisions = iter(decisions)

    def randrange(self, bound):
        choice = next(self.decisions, 0)
        assert 0 <= choice < bound
        return choice


def proposal_atoms():
    rng = Random(6547)
    g = ProjectiveLines(5)
    t = Q(1, 100)
    law = ProjectiveQuartetLaw(g.raw_rows((1 << 7)-1), t=t)
    assert law.exception == 0
    unit = 1 << law.exception
    checked = 0
    for center in (0, 3, 17):
        start = law.base ^ g.linear[center]
        assert law._try_junction(Choices([center, 0])) == start ^ unit
        assert law._try_junction(Choices([center, 0, law.ratio.denominator-1])) is None
        errors = [0, unit, 2, 3, 7, g.linear[1]]
        errors.extend(rng.getrandbits(g.points) for _ in range(100))
        for error in errors:
            seed = [center, law.vacant_seeds] + [1-(error >> i & 1) for i in range(g.points)]
            word = start ^ error
            result = law._try_junction(Choices(seed))
            if error == unit or g.nearest(word ^ law.base) != center:
                assert result is None
                continue
            assert result == word
            size = error.bit_count()
            energy = law.source_loss(word)-law.minimum
            acceptance = law.step**size * law.ratio**(energy-law.slope*size)
            assert Q(1, law.den**size)*acceptance == law.ratio**energy and 0 < acceptance <= 1
            checked += 1
    return checked


def source_and_native():
    rng = Random(947)
    words = full_draws = scored_rows = 0
    for s in (2, 3):
        g = ProjectiveLines(s)
        noisy = g.syndrome(rng.getrandbits(g.points)) ^ ((1 << (g.order//4-1))-1)
        raw = list(g.raw_rows(noisy))
        rng.shuffle(raw)
        for dec in (False, True):
            for t in (COLD, Q(1, 2), Q(1)):
                law = ProjectiveQuartetLaw(raw, dec, t)
                _, _, blocks = print_native(raw, dec)
                hs = thermal_table(dec, t)
                actual = 0
                for x in range(1 << g.points):
                    counts = profile(raw, x)
                    loss = (g.syndrome(x) ^ noisy).bit_count()
                    assert counts == (loss, 3*(len(g.lines)-loss), 3*loss, len(g.lines)-loss)
                    actual += prod(h**k for h,k in zip(hs, counts))
                    words += 1
                assert law.relative_partition(Q(1, 1000)) == (1 << (len(raw)+1))*actual
                minimum_word = law.minimum_word()
                assert sum(direct_loss(block, minimum_word) for block in blocks) == g.order//4-1
                for _ in range(2):
                    full = law.sample_exact(rng)
                    sources = {v: full[v] for v in law.names[1:]}
                    conditional_atom(raw, sources, full, dec, t)
                    full_draws += 1
                    scored_rows += sum(map(len, blocks))
    # At t=1 arbitrary deep signings have a full uniform word and an exact count.
    g = ProjectiveLines(4)
    flat = ProjectiveQuartetLaw(g.raw_rows(rng.getrandbits(len(g.lines))), True, 1)
    assert flat.minimum is None
    full = flat.sample_exact(rng)
    assert flat.relative_partition(1) == 1 << len(full)
    return words, full_draws+1, scored_rows


def independent_large_histogram(g, signs):
    free = [v for v in range(1, g.order) if v & (v-1)]
    halves = []
    for group in (free[::2], free[1::2]):
        values = [0]
        for a in group:
            values += [w ^ g.stars[a] for w in values]
        halves.append(values)
    counts = [0] * (len(g.lines)+1)
    for left in halves[0]:
        x = left ^ signs
        for right in halves[1]:
            counts[(x ^ right).bit_count()] += 1
    return counts


def growing_native():
    rng = Random(421)
    g = ProjectiveLines(5)
    signs = (1 << 7)-1
    rows = g.raw_rows(signs)
    hist = independent_large_histogram(g, signs)
    assert sum(hist) == 1 << 26 and hist[:8] == [0]*7+[1]
    checks = 0
    warm_observations = []
    for dec in (False, True):
        t = Q(1, 1000)
        law = ProjectiveQuartetLaw(rows, dec, t)
        exact = g.order * sum(count*law.ratio**(e-7) for e, count in enumerate(hist) if count)
        tolerance = Q(1, 1000)
        estimate = law.relative_source_sum(tolerance)
        assert estimate < exact <= (1+tolerance)*estimate
        assert law.relative_partition(tolerance) == (1 << (len(rows)+1))*law.good**148*law.bad**7*estimate
        warm = ProjectiveQuartetLaw(rows, dec, Q(1,100))
        sampled = [warm.source_loss(warm.sample_junction(rng)) for _ in range(256)]
        one_above = sampled.count(8)
        total = sum(count*warm.ratio**(e-7) for e, count in enumerate(hist) if count)
        assert 0 < one_above and abs(Q(one_above, 256)-warm.ratio/total) < Q(1,10)
        warm_observations.append(one_above)
        full = warm.sample_exact(rng)
        conditional_atom(rows, {v: full[v] for v in warm.names[1:]}, full, dec, warm.t)
        # Force genuinely positive microscopic thermal draws on the 620-clause input.
        cold = ProjectiveQuartetLaw(rows, dec)
        _, last, blocks = print_native(rows, dec)
        for _ in range(2):
            full = cold.sample_exact(rng)
            assert len(full) == last and direct_loss(rows, full) >= 7
            assert sum(direct_loss(block, full) for block in blocks) >= direct_loss(rows, full)
            checks += sum(map(len, blocks))
        witness = cold.minimum_word()
        assert direct_loss(rows, witness) == sum(direct_loss(b, witness) for b in blocks) == 7
        assert 32*direct_loss(rows, witness) < 3*len(rows)
    large = ProjectiveLines(7)
    largest = ProjectiveQuartetLaw(large.raw_rows((1 << 31)-1))
    assert largest.exception == 0 and largest.minimum == 31
    assert largest.product_seeds < 2*largest.vacant_seeds
    for _ in range(8):
        word = largest.sample_junction(rng)
        assert largest.source_loss(word) >= 31
    return sum(hist), hist[7:10], warm_observations, checks, (large.points, len(largest.rows), largest.minimum)


if __name__ == "__main__":
    print("exact thermal polynomial evaluations", thermal_identities(), flush=True)
    print("bounded-distance decodes and exact majority ties", radius_and_ties(), flush=True)
    print("nonprojective Steiner rejection and declared full names", recognition_controls(), flush=True)
    print("nearest-center finite energy prices", center_prices(), flush=True)
    print("accepted scripted native-law proposal atoms", proposal_atoms(), flush=True)
    print("literal source weights, full draws, scored microscopic rows", source_and_native(), flush=True)
    print("31-site exact orbit census, lowest bins, warm one-defect draws, native clauses, 127-site endpoint", growing_native(), flush=True)
