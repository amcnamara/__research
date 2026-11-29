"""Printed star interference, exact measurement ranks and growing integer-code margins."""

from collections import Counter
from fractions import Fraction as F
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from coherent_sign_reads_for_a_hidden_witness import PrintedTagOracle, TagInterrogation
from completing_balanced_physical_witnesses import affine_chain
from native_witness_weights_on_the_common_template import registered_error
from one_hidden_witness_and_latin_source_operations import outlier_source, outlier_word
from retained_witnesses_for_exact_balanced_completion import AffineWitnesses
from sixteen_tag_stars_after_coherent_reads import (
    LEAVES, SixteenStarChecks, StarProjection, floor_log2,
    frequency_amplitude, rounded_dimension,
)


class ForcedBits:
    """Rank zero or the final rank forces a requested bit on a positive-weight path."""
    def __init__(self, cells, measurement, first):
        self.cells, self.measurement, self.first = cells, measurement, first
        self.index = 0

    def randrange(self, stop):
        if self.index == self.cells:
            self.index += 1
            assert stop == 16
            return self.first
        bit = (self.measurement >> self.index) & 1
        self.index += 1
        return (stop-1) if bit else 0


def arithmetic():
    step = F(3**12, 1 << 19)
    assert step**64 > 2 > step**32
    orbit = sorted(step**j/F(2)**floor_log2(step**j) for j in range(65))
    assert max(right/left for left, right in zip(orbit, orbit[1:]+[2*orbit[0]])) <= step
    assert F(14312, 13527)**16 > 2 and F(167, 162) > 1
    checks = 0
    for k in (15, 16, 19, 22, 30):
        for b in range(k+1):
            model = StarProjection(k, b)
            kernels = model.kernels()
            direct = TagInterrogation(k, b)
            assert all(kernels[j] == direct.kernel(j) for j in range(k+1))
            norm = 0
            for i in range(16):
                for j in range(k-LEAVES+1):
                    value = model.orbit_amplitude(kernels, i, j)
                    norm += comb(LEAVES, i)*comb(k-LEAVES, j)*value**2
                    checks += 1
            assert norm == (1 << k)*model.norm
            assert (model.center**2+LEAVES*model.leaf**2)/F(norm) == model.hit
            assert 0 < model.preparation <= 1
    # Check the actual Hadamard/ancilla amplitude, including the negative cases.
    for ones in range(16):
        mask = (1 << ones)-1
        signed = frequency_amplitude(mask)
        emitted = sum((-1 if signed < 0 else 1) for u in range(16) if u < abs(signed))
        assert emitted == 16-2*ones
    return checks


def literal_circuit():
    rng = Random(159743)
    n, base, common_draw = affine_chain(7)
    code = AffineWitnesses(n, base)
    k, b = 22, 3
    p = F(1, code.size+1)
    e = 9*p*p
    routine = SixteenStarChecks(n, k, code.size+1, b)
    model = routine.projection
    assert (n, len(code.basis)) == (15, 8)
    assert model.face_hit == F(15808, 1 << k)
    assert model.hit == F(188292424, 11171*(1 << k))
    assert model.face_hit < p < model.hit and routine.guide_price(e) == 0
    assert (p-model.face_hit)/e == F(528649, 589824)
    assert model.preparation == F(11171, 19136)
    outcomes = Counter()
    kernels = model.kernels()
    for secret in (0, (1 << k)-1, 12345, rng.getrandbits(k)):
        total, rows = outlier_source(n, base, k, secret)
        assert (total, len(rows)) == (147, 527)
        masks = literal_masks(rows)
        star = outlier_word(n, k, secret)
        oracle = PrintedTagOracle(rows, len(base), n)
        state = routine.signed_frequencies(oracle)
        assert oracle.calls == b and sum(a*a for a in state.values()) == model.norm
        for mask, a in state.items():
            expected = frequency_amplitude(mask)*(-1)**((secret&mask).bit_count() % 2)
            assert a == expected
            outcomes['printed frequency amplitudes'] += 1
        for i in range(16):
            for j in range(k-LEAVES+1):
                error = ((1 << i)-1) | (((1 << j)-1) << LEAVES)
                y = secret^error
                amplitude = sum(a*(-1)**((y&mask).bit_count() % 2) for mask, a in state.items())
                assert amplitude == model.orbit_amplitude(kernels, i, j)
                outcomes['interference sums'] += 1
        verified = []
        def point_test(word):
            verified.append(word)
            outcomes['literal check rows'] += len(masks)
            ok = loss(masks, word) == 0
            assert ok == (word == star)
            return ok

        errors = [0, *(1 << i for i in range(LEAVES)), 1 << LEAVES]
        for idx, error in enumerate(errors):
            for first in (0, 5, 15):
                verified.clear()
                oracle = PrintedTagOracle(rows, len(base), n)
                result = routine.inspect(oracle, point_test, ForcedBits(k, secret^error, first))
                assert oracle.calls == b and len(set(verified)) == len(verified)
                if idx < 16:
                    assert result == star and len(verified) == 1+(idx-first) % 16
                else:
                    assert result is None and len(verified) == 16
                outcomes['forced named-list transcripts'] += 1
        for _ in range(16):
            oracle = PrintedTagOracle(rows, len(base), n)
            verified.clear()
            def no_guide(_):
                raise AssertionError("a zero-guide draw requested the guide")
            word = routine.draw(common_draw, no_guide, oracle, point_test, rng)
            assert not loss(masks, word) and oracle.calls <= b and len(verified) <= 16
            outcomes['corrected witnesses'] += 1
    # Larger read budget uses genuinely negative input frequencies and cancels
    # all masks of weight eight, before taking phases from actual printed signs.
    k, b, secret = 15, 9, 17031
    _, rows = outlier_source(n, base, k, secret)
    wide = SixteenStarChecks(n, k, code.size+1, b)
    oracle = PrintedTagOracle(rows, len(base), n)
    signed = wide.signed_frequencies(oracle)
    assert oracle.calls == b and sum(a*a for a in signed.values()) == wide.projection.norm
    for mask in range(1 << k):
        amplitude = frequency_amplitude(mask) if mask.bit_count() <= b else 0
        assert signed.get(mask, 0) == amplitude*(-1)**((mask&secret).bit_count() % 2)
        outcomes['negative pre-query amplitudes'] += amplitude < 0
        outcomes['cancelled weight-eight amplitudes'] += mask.bit_count() == 8 and mask not in signed
    return dict(outcomes)


def native_growth():
    rng = Random(1067)
    table = []
    for t, expected_d, expected_floor in ((175,134,121), (204,156,143), (233,178,164),
                                          (266,203,189), (299,228,213), (484,368,353),
                                          (525,399,384), (689,523,508)):
        k = 4*t
        model = StarProjection(k, t)
        d, in_window = rounded_dimension(model)
        assert in_window and d == expected_d and 2*d-1 <= k
        n, base, _ = affine_chain(d-1)
        code = AffineWitnesses(n, base)
        assert len(code.basis) == d
        secret = rng.getrandbits(k)
        total, rows = outlier_source(n, base, k, secret)
        masks = literal_masks(rows)
        assert (total, len(rows)) == (2*d-1+6*k, 22*k+6*d-5)
        assert not loss(masks, outlier_word(n, k, secret))
        assert loss(masks, outlier_word(n, k, secret^1)) == 1
        assert not loss(masks, code.uniform(rng))
        p = F(1, code.size+1)
        e = (d+1)*p*p
        assert model.face_hit < p <= model.hit and model.preparation > F(1, 4)
        face_calls = (p-model.face_hit)/e
        assert floor_log2(face_calls) == expected_floor
        # The original balanced-program strengths also cover a retained full report.
        padded = total+2
        registers = padded+1+9*comb(padded, 3)
        program = 48*comb(registers+2, 3)
        _, eta = registered_error(program, 1)
        assert eta < F(1, 1 << 16)
        full_lower = ((1-F(1, 1 << 15))*p-model.face_hit)/e
        table.append((k, d, len(rows), expected_floor, floor_log2(full_lower)))
    return table


if __name__ == "__main__":
    print("exact orbit interference weights", arithmetic(), flush=True)
    print("literal quantum layers and check paths", literal_circuit(), flush=True)
    print("signs, code dimension, source rows, exact witness and retained full guide log floors",
          native_growth())
