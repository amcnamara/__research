"""Price a low-failure component using its true signed boundary and its exterior words."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from check_pivot_words_from_signed_minimal_conflict_volumes import paths


def literal_masks(pairs):
    sites = sorted({abs(v) for pair in pairs for v in pair})
    demands = []
    for bits in product((0, 1), repeat=len(sites)):
        word = dict(zip(sites, bits))
        mask = sum(1 << i for i, pair in enumerate(pairs)
                   if all(word[abs(v)] == (v < 0) for v in pair))
        demands.append(mask)
    return demands, len(sites)


def low_event_checks():
    rng = Random(23791)
    cases = high = low = mode_scores = 0
    for pairs in (paths(), paths() + [(2, 6)], paths() + [(2, -4), (3, 5)]):
        demands, n = literal_masks(pairs)
        width = len(pairs)
        masks = range(1 << width)
        costs = [min((mask & d).bit_count() for d in demands) for mask in masks]
        tau = min(d.bit_count() for d in demands)
        priors = [[p] * width for p in (0, 2, 5, 8, 14, 15, 16)]
        priors.extend([rng.randrange(1, 16) for _ in pairs] for _ in range(40))
        for raw in priors:
            # raw/16 is the probability of activating the original signed row.
            weights = [prod(q if mask >> i & 1 else 16 - q for i, q in enumerate(raw))
                       for mask in masks]
            total = 16 ** width
            assert sum(weights) == total
            success = sum(w for mask, w in enumerate(weights) if costs[mask] == 0)
            cover = [prod(16 - q if d >> i & 1 else 16 for i, q in enumerate(raw))
                     for d in demands]
            assert max(cover) <= success <= sum(cover)
            for lam in (F(1, 16), F(1, 8), F(1, 4), F(1, 2)):
                preferred = sum(F(q, 16) < lam for q in raw)
                assert F(success, total) <= 2**n * (1-lam)**max(0, tau-preferred)
                cases += 1
            if 2*success < total:
                high += 1
                continue
            low += 1
            mode = sum(1 << i for i, q in enumerate(raw) if q >= 8)
            demand = demands[cover.index(max(cover))]
            assert 2**(n+1) * max(cover) >= total
            assert (mode & demand).bit_count() <= n+1
            for mask in masks:
                assert costs[mask] <= n+1 + (mask ^ mode).bit_count()
                mode_scores += 1
    assert high and low
    return cases, high, low, mode_scores


def graph_checks():
    # Two literal exterior components share precisely their first pivot. Compare the
    # actual joint loss indicators with the covariance from the single shared bit.
    demands, _ = literal_masks(paths())
    table = [all(mask & d for d in demands) for mask in range(512)]
    counts = [sum(table[2*z+x] for z in range(256)) for x in (0, 1)]
    assert counts[0] < counts[1]
    checked = 0
    for opposite in (0, 1):
        joint = [sum(table[2*a+x] and table[2*b+(x ^ opposite)]
                     for a in range(256) for b in range(256)) for x in (0, 1)]
        assert joint == [counts[x] * counts[x ^ opposite] for x in (0, 1)]
        for q in (F(1, 19), F(1, 3), F(1, 2), F(9, 10)):
            p = ((1-q)*counts[0] + q*counts[1])/256
            other = ((1-q)*counts[opposite] + q*counts[1 ^ opposite])/256
            covariance = ((1-q)*joint[0]+q*joint[1])/256**2 - p*other
            assert covariance == (-1)**opposite * q*(1-q)*F(counts[1]-counts[0], 256)**2
            assert (covariance < 0) == bool(opposite)
            checked += 1
    # With two extra shared bits, an opposite essential name can coexist with
    # positive covariance. Pairwise semantic necessity uses the single-contact premise.
    pair = [(w and (x or y), w and ((not x) or y)) for w, x, y in product((0, 1), repeat=3)]
    assert 8 * sum(a and b for a, b in pair) > sum(a for a, _ in pair)*sum(b for _, b in pair)
    return checked, 4 * 256**2


def cover_marks():
    # Two balanced stars contact four entire components, each with two copies.
    frames = ((1, 1, -1, -1), (1, -1, 1, -1))
    scores = []
    for mask in range(256):
        mark = [[(mask >> (2*c+i)) & 1 for i in (0, 1)] for c in range(4)]
        old_sum = sum(abs(sum(sign * mark[c][choice[c]] for c, sign in enumerate(frame)))
                      for choice in product((0, 1), repeat=4) for frame in frames)
        values = [sum(abs(sum(sign * mark[c][i ^ ((perms >> (4*p+c)) & 1)]
                              for c, sign in enumerate(frame)))
                      for p, frame in enumerate(frames) for i in (0, 1))
                  for perms in range(256)]
        assert sum(values) * 16 == 2 * old_sum * 256
        for perms in range(256):
            assert all(abs(values[perms] - values[perms ^ (1 << j)]) <= 2 for j in range(8))
        scores.append(max(values))
    return len(scores)*256, len(scores)*256*8


def hard_constants():
    eta = F(1, 2**25)
    log2_upper = F(694, 1000)
    for denominator, lower in ((4096, 4123), (8192, 4021), (10000, 3976), (65536, 2598)):
        extreme = F(169, 400)-36*eta-120*eta*log2_upper*denominator
        assert extreme > F(lower, 10000)
    mode_loss = F(155+73, 8000)+60*eta
    assert mode_loss < F(28502, 10**6)
    assert mode_loss+F(13, 200) < F(3, 32)
    assert 8*(F(3, 32)-mode_loss) > F(52198, 100000)
    assert F(169, 200)-312*eta > F(84499, 100000)
    gap = F(1, 8)-9*eta-mode_loss
    assert 8*gap**2-1200*eta*log2_upper > log2_upper/10
    base_eta = F(1, 2**48)
    delta = (F(27065987806868645, 288230376151711744)-F(3, 32))/8
    assert 40*base_eta*log2_upper < delta**2/16
    assert F(comb(30, 15), 2**31)+33*base_eta+3*delta < F(73, 1000)
    assert 42*base_eta < 40*eta and 19*base_eta < 18*eta
    return mode_loss, gap


if __name__ == "__main__":
    print("Local union bounds, high and low cases, scored perturbed modes", low_event_checks())
    print("Single-contact prior comparisons and literal joint atoms", graph_checks())
    print("Lifted star mark sums and one-switch comparisons", cover_marks())
    print("Mode loss ceiling and fair mean gap", hard_constants())
