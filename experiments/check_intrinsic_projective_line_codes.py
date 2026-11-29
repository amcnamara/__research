"""Recover scrambled binary line codes and challenge the shell and rank premises."""

from collections import Counter
from itertools import combinations
from random import Random

from equality_sign_queries import rank
from intrinsic_projective_line_codes import LineCodeAtlas
from projective_line_native_profiles import ProjectiveLines
from sampling_separable_native_loss import active_bits
from sampling_signed_projective_line_quartets import recover_line_signs


def span(basis):
    values = [0]
    for x in basis:
        values += [v ^ x for v in values]
    return values


def code_recoveries():
    rng = Random(3851)
    certificates = recovered = 0
    for s in (3,4,5,7):
        g = ProjectiveLines(s)
        available = [i for i in range(1, g.order) if i & (i-1)]
        for _ in range(3):
            places = rng.sample(range(2*len(g.lines)), len(g.lines))
            permute = lambda x: sum(1 << places[i] for i in active_bits(x))
            basis = [permute(g.stars[i]) for i in available]
            for _ in range(4*len(basis)):
                i,j = rng.sample(range(len(basis)), 2)
                basis[i] ^= basis[j]
            if s <= 4:
                words = span(basis)
                histogram = Counter(w.bit_count() for w in words)
                assert set(w % 4 for w in histogram) == {0,3}
                d = min(w for w in histogram if w > 0)
                minima = [w for w in words if w.bit_count() == d]
            else:
                minima = [permute(star) for star in g.stars[1:]]
                words = [permute(g.syndrome(rng.getrandbits(g.points))) for _ in range(8)]
            rng.shuffle(minima)
            atlas = LineCodeAtlas(basis, minima)
            assert {atlas.canonical(w) for w in minima} == set(g.stars[1:])
            for word in words:
                line_word = atlas.canonical(word)
                assert atlas.original(line_word) == word
                corrected, errors = recover_line_signs(g, line_word)
                assert not errors and g.syndrome(corrected) == line_word
                recovered += 1
            cert_errors = rng.sample(places, g.order//4-1)
            received = words[-1] ^ sum(1 << i for i in cert_errors)
            corrected, errors = recover_line_signs(g, atlas.canonical(received))
            assert atlas.original(g.syndrome(corrected)) == words[-1]
            assert atlas.original(errors) == sum(1 << i for i in cert_errors)
            certificates += 1
    return certificates, recovered


def switched_incidence():
    g = ProjectiveLines(4)
    lines = set(g.lines) - {(1,2,3), (1,4,5), (2,4,6), (3,5,6)}
    lines.update(((1,2,4), (1,3,5), (2,3,6), (4,5,6)))
    stars = [sum(1 << i for i,line in enumerate(sorted(lines)) if a in line) for a in range(1,16)]
    assert all((u & v).bit_count() == 1 for u,v in combinations(stars,2))
    assert all(u.bit_count() == 7 for u in stars)
    dimension = rank(stars)
    assert dimension > 11
    try:
        LineCodeAtlas(stars, stars)
    except ValueError:
        pass
    else:
        raise AssertionError("the rank-increasing Steiner trade was accepted")
    return dimension


if __name__ == "__main__":
    print("scrambled certified codes and restored complete codewords",code_recoveries(),flush=True)
    print("Steiner trade with identical point and pair counts, increased rank",switched_incidence(),flush=True)
