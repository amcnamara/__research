"""Literal threshold events, signed mark laws, and rational verifier margins."""

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, prod
from random import Random

from check_modes_of_whole_component_failure_priors import literal_masks
from check_pivot_words_from_signed_minimal_conflict_volumes import paths


def marked_difference(u, v):
    """Expected absolute 15+15 marked count difference, divided by thirty."""
    def masses(q):
        a, d = q.numerator, q.denominator
        return [comb(15, i)*a**i*(d-a)**(15-i) for i in range(16)]
    left, right = masses(u), masses(v)
    total = sum(abs(i-j)*p*q for i, p in enumerate(left) for j, q in enumerate(right))
    return F(total, 30*u.denominator**15*v.denominator**15)


def equal_marks(h, n):
    masses = [comb(15, i)*h**i*(n-h)**(15-i) for i in range(16)]
    earlier = weighted = total = 0
    for i, mass in enumerate(masses):
        total += mass*(i*earlier-weighted)
        earlier += mass
        weighted += i*mass
    return F(total, 15*n**30)


def upper_root(value, scale=10**11):
    return F(1+isqrt((scale**2*value.numerator)//value.denominator), scale)


def certified_margins():
    eta, n = F(1, 2**25), 4000
    log2_upper = F(694, 1000)
    j = [equal_marks(h, n) for h in range(n+1)]
    assert j == list(reversed(j))
    assert all(j[i]-j[i-1] >= j[i+1]-j[i] for i in range(1, n))
    exact = {}
    for lam, target in ((F(1, 2), F(11569, 100000)), (F(9, 20), F(10747, 100000)),
                        (F(2, 5), F(96876, 10**6)), (F(99, 256), F(93873, 10**6)),
                        (F(1931, 5000), F(93754, 10**6))):
        bounds = []
        for h in range(n):
            p = F(h, n)
            root = upper_root(F(15, 2)*log2_upper*eta*(1-p))
            bounds.append(lam/4+(F(1, 8)-lam/4)*p-max(j[h:h+2])/8
                          -root-(18+F(81, 8))*eta)
        assert min(bounds) > target
        exact[lam] = min(bounds)
    assert exact[F(1931, 5000)] > F(3, 32)
    assert 8*(exact[F(1, 2)]-F(3, 32)) > F(1755, 10000)
    assert 2*(exact[F(1, 2)]-F(3, 32)) > F(4388, 100000)
    assert 2*(exact[F(9, 20)]-F(3, 32))/F(9, 20) > F(61, 1000)
    assert 2*(exact[F(2, 5)]-F(3, 32))/F(2, 5) > F(156, 10000)
    return [(str(q), round(float(v), 9)) for q, v in exact.items()]


def reference_controls():
    checked = 0
    laws = [F(i, 12) for i in range(13)]
    for u, v in product(laws, repeat=2):
        shared = (u+v)/2
        assert marked_difference(u, v) <= marked_difference(shared, shared)+abs(u-v)/2
        assert marked_difference(u, u) == equal_marks(u.numerator, u.denominator)
        for weight in (F(1, 7), F(1, 2), F(4, 5)):
            mean = weight*u+(1-weight)*v
            assert (weight*marked_difference(u, u)+(1-weight)*marked_difference(v, v)
                    <= equal_marks(mean.numerator, mean.denominator))
            checked += 1
    return checked


def threshold_controls():
    rng = Random(54126)
    four = [(1, 2), (-1, 2), (1, -2), (-1, -2)]
    unate = quantiles = excesses = 0
    for pairs in (paths()+[(1, 8)], 2*four+[(1, 3)], four+[(3*a, 2*b) for a, b in four]+[(1, 5), (5, 3)]):
        demands, n = literal_masks(pairs)
        width = len(pairs)
        masks = range(1 << width)
        full = (1 << width)-1
        actual = [min((z & d).bit_count() for d in demands) for z in masks]
        tau = actual[full]
        for ceiling in range(tau+1):
            bad = [k > ceiling for k in actual]
            essential = sum(1 << i for i in range(width)
                            if any(bad[z] != bad[z ^ (1 << i)] for z in masks))
            free = full ^ essential
            erased = free
            while True:
                kept = full ^ erased
                for d in demands:
                    received = erased | (kept & ~d)
                    assert (tau-(kept & d).bit_count() <= actual[received] <= ceiling)
                    unate += 1
                # All-erased rows are inessential for this *particular* ceiling.
                assert 4*ceiling >= 4*tau - kept.bit_count()
                if erased == 0:
                    break
                erased = (erased-1) & free
            for _ in range(12):
                raw = [rng.randrange(1, 16) for _ in pairs]
                weights = [prod(q if z >> i & 1 else 16-q for i, q in enumerate(raw)) for z in masks]
                good = sum(w for z, w in enumerate(weights) if not bad[z])
                if 2*good < 16**width:
                    continue
                cover = [sum(w for z, w in enumerate(weights) if (z & d).bit_count() <= ceiling)
                         for d in demands]
                d = demands[cover.index(max(cover))]
                assert 2**(n+1)*max(cover) >= 16**width
                chosen = [i for i in range(width) if d >> i & 1][:tau]
                mean = sum(F(raw[i], 16) for i in chosen)
                assert max(0, mean-ceiling)**2 <= F(tau*(n+1), 2)*F(694, 1000)
                for lam in (F(1931, 5000), F(2, 5), F(9, 20), F(1, 2)):
                    excess = sum(max(F(), lam-F(raw[i], 16)) for i in chosen)
                    assert mean >= lam*tau-excess
                    excesses += 1
                quantiles += 1
    return unate, quantiles, excesses


if __name__ == "__main__":
    print("Local threshold boundaries, half-mass quantiles and capped bias sums", threshold_controls())
    print("Reference signed-binomial and mixture comparisons", reference_controls())
    print("Certified verifier-budget lower bounds", certified_margins())
