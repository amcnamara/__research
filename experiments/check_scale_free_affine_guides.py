"""Exact small-support tests for uniform recovery from unnormalized affine-guide scores."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import product
from math import prod
from operator import xor
from random import Random


def translated_flats(n):
    """Enumerate every affine subspace by growing independent directions and translating."""
    space = 1 << n
    spans = {frozenset({0})}
    for direction in range(1, space):
        spans |= {v | frozenset(x ^ direction for x in v) for v in spans}
    return sorted({tuple(sorted(origin ^ x for x in v)) for v in spans for origin in range(space)})


def flatten(weights):
    z = sum(weights)
    assert z > 0 and min(weights) >= 0
    return tuple(F(w, z) for w in weights)


def tuple_law(weights, shots):
    support = [i for i, w in enumerate(weights) if w]
    direct = Counter()
    # Literal independent tuples, including repeated words and translated origins.
    for words in product(support, repeat=shots):
        direct[reduce(xor, words, 0)] += prod(weights[i] for i in words)
    return flatten([direct[i] for i in range(len(weights))]), len(support)**shots


def exact_laws():
    from scale_free_affine_guides import convolution_weights, correction_weights

    tuples = distributions = corrected = translations = singletons = characters = 0
    for n in (1, 2, 3):
        for support in translated_flats(n):
            weights = [F(2+(3*i+n)%7, 2+(i+1)%3) if i in support else F(0)
                       for i in range(1 << n)]
            scaled = [w*F(319, 1009) for w in weights]
            target = tuple(F(x in support, len(support)) for x in range(1 << n))
            law = flatten(weights)
            reverse_moment = sum(target[x]**2 / law[x] for x in support)
            for character in range(1 << n):
                plus = [x for x in support if (x & character).bit_count()%2 == 0]
                if len(plus) in (0, len(support)):
                    continue
                assert 2*len(plus) == len(support)
                bias = 2*sum(law[x] for x in plus)-1
                assert reverse_moment * (1-bias**2) >= 1
                characters += 1
            translations += 0 not in support
            singletons += len(support) == 1
            for shots in ((1, 3, 5) if len(support) <= 4 else (1, 3)):
                direct, count = tuple_law(weights, shots)
                tuples += count
                computed = convolution_weights(weights, shots)
                assert all(isinstance(w, int) for w in computed)
                assert flatten(computed) == direct == flatten(convolution_weights(scaled, shots))
                assert {x for x, p in enumerate(direct) if p} == set(support)
                distributions += 1
                for bits in (1, 2, 4):
                    rare = F(1, 1 << bits)
                    expected = tuple((u-(1-rare)*p)/rare for u, p in zip(target, direct))
                    if min(expected) < 0:
                        continue
                    for table in (weights, scaled):
                        residual = correction_weights(table, shots, bits)
                        assert all(isinstance(w, int) for w in residual)
                        assert flatten(residual) == expected
                        assert tuple((1-rare)*p+rare*q for p, q in zip(direct, flatten(residual))) == target
                        corrected += len(weights)
    # A translated line whose correction has exactly zero mass at its heavier point.
    special = [0, F(1, 7), F(2, 7), 0]
    assert flatten(correction_weights(special, 1, 2)) == (0, 1, 0, 0)
    return distributions, tuples, corrected, translations, singletons, characters


class FirstBranch(Random):
    """Fix only the initial rare-branch coin; use normal fresh bits afterwards."""
    def __init__(self, seed, rare):
        super().__init__(seed)
        self.first = True
        self.rare = rare

    def getrandbits(self, bits):
        if self.first:
            self.first = False
            return 0 if self.rare else 1
        return super().getrandbits(bits)


def weighted_draw(weights, rng):
    index = rng.randrange(sum(weights))
    for x, weight in enumerate(weights):
        if index < weight:
            return x
        index -= weight
    raise AssertionError("guide interval exhausted")


def public_draws():
    from scale_free_affine_guides import draw_uniform

    calls = score_entries = draws = 0
    for weights in ([0, 0, 0, 5], [0, 4, 3, 0], [0, 1, 2, 0, 3, 0, 0, 2], [1, 2, 3, 4]):
        n = len(weights).bit_length()-1
        for rare in (False, True):
            for scale in (F(1, 19), F(31, 7)):
                samples, scored = [], []

                def guide(rng):
                    x = weighted_draw(weights, rng)
                    samples.append(x)
                    return x

                def score(x):
                    scored.append(x)
                    return scale * weights[x]

                rng = FirstBranch(8131+n, rare)
                result = draw_uniform(n, 2, guide, score, rng)
                assert weights[result] and not rng.first
                if rare:
                    assert set(scored) == set(range(1 << n))
                else:
                    assert not scored and len(samples)%2 == 1
                    assert result == reduce(xor, samples)
                score_entries += len(scored)
                calls += len(samples)
                draws += 1
    return draws, calls, score_entries


def native_completions():
    # A warm two-copy ring has one orientation bit. Both sectors are maxima
    # in this test, so the signed selector correction can use the uniform
    # guide result directly before filling all Boolean and color coordinates.
    from check_xor_output_parity_path import small
    from completing_balanced_physical_witnesses import GrowingParityStage, UniformMaximumCorrection
    from physical_bias_on_sparse_matching_chains import prepare_physical_draw
    from scale_free_affine_guides import draw_uniform

    body, rows = small(2, {})

    @lru_cache(maxsize=2)
    def fixed(word):
        return GrowingParityStage(body.stage, {(0, 1): word[0]}, copies=2)

    masses = [fixed(bytes((x,))).exact_count() for x in (0, 1)]
    assert max(masses) < 2*min(masses)
    weights = (1, 3)
    def uniform(rng):
        x = draw_uniform(1, 2, lambda gen: weighted_draw(weights, gen),
                         lambda x: F(weights[x]*7, 13), rng)
        return bytes((x,))

    law = UniformMaximumCorrection(1, uniform, lambda _: True, 8)
    draw = prepare_physical_draw(law, fixed, body)
    rng = Random(82621)
    seen = set()
    for _ in range(6):
        bits, colors = draw(rng)
        assert set(bits) == {abs(l) for row in rows for l in row}
        assert set(bits.values()) <= {0, 1}
        assert len(colors) == (body.stage.base.spacer+1)*len(rows)
        assert set(colors) <= {0, 1, 2}
        seen.add(bits[4] ^ bits[9])
    assert seen == {0, 1}
    return len(rows), 6


def main():
    laws, tuples, corrected, shifted, singleton, characters = exact_laws()
    draws, calls, scores = public_draws()
    rows, native = native_completions()
    print(f"{laws} odd convolution laws, {tuples} literal tuples, {corrected} residual atom checks")
    print(f"{shifted} translated off-zero supports, {singleton} singleton supports, "
          f"{characters} character-bias bounds")
    print(f"{draws} public branch-controlled draws, {calls} guide reports, {scores} score reads")
    print(f"{native} complete Boolean and color draws on the {rows}-row miniature")


if __name__ == "__main__":
    main()
