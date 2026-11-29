"""Verify unswitched and renamed pair kernels, the full finite witness list and loss gaps."""

from fractions import Fraction as F
from random import Random

from spectral_repair_on_unsubdivided_vote_layers import balanced_rows, pair_kernel_candidates, survey
from spectral_starts_on_switched_matching_sources import SignedPairStart


def printed_controls():
    comparisons = decodings = witnesses = 0
    rng = Random(819)
    for n in (2, 4, 8, 16, 32):
        for marked in (False, True):
            rows, _ = balanced_rows(n, 1, 73+n, matching=marked)
            names = list(range(1, 3*n+1))
            rng.shuffle(names)
            switch = rng.getrandbits(3*n)
            transformed = [tuple((1 if lit > 0 else -1) *
                                 (-1 if switch >> (abs(lit)-1) & 1 else 1)*names[abs(lit)-1]
                                 for lit in reversed(row)) for row in reversed(rows)]
            translated = sum((switch >> i & 1) << (names[i]-1) for i in range(3*n))
            model = SignedPairStart(transformed, rng)
            dimensions, candidates = pair_kernel_candidates(model)
            assert dimensions == (2, 2, 2) and len(set(candidates)) == 8
            assert translated in candidates and model.repair.ordinary_loss(translated) == 0
            accepted = {y for y in candidates if model.repair.ordinary_loss(y) == 0}
            centers = {translated ^ g for g in model.repair.shifts}
            assert accepted <= centers
            if n <= 4:
                found = set()
                for y in range(1 << (3*n)):
                    actual = model.repair.ordinary_loss(y)
                    distance = min((g ^ y).bit_count() for g in centers)
                    for g in centers:
                        if (y ^ g).bit_count() == distance:
                            assert 25*(actual-model.repair.ordinary_loss(g)) >= model.repair.degree*distance
                            comparisons += 1
                    if actual == 0:
                        found.add(y)
                assert found == accepted
                witnesses += len(found)
            decodings += 1
    return decodings, witnesses, comparisons


def constants():
    degree = 12288
    rows = []
    for d in (degree, 1536*128, 1536*128**2):
        mean = F(7*127, 96*128)
        assert mean > F(9, 125)
        assert (mean-F(1, 20))**2 / (2*mean) > F(1, 300)
        assert d//300 > 14 and F(d, 20)-2 >= F(d, 25)
        assert F(127*7, 128*32)-F(1, 256)-F(2, d) >= F(1, 25)
        assert 8*12 <= 128 and 2*128*3*d < 1 << (3*min(d//2, 50))
        rows.append(d)
    assert F(2*72, 3*100)**3 < F(1, 9)
    return rows


if __name__ == "__main__":
    print("renamed kernel decodings, enumerated perfect words, nearest-center loss tests",
          printed_controls(), flush=True)
    print("three certified degrees", constants(), flush=True)
    result = survey(8)
    assert (result["initial_hits"], result["hits"], result["minimum_visited"]) == (0, 224, 0)
    print("full canonical menu", result, flush=True)
