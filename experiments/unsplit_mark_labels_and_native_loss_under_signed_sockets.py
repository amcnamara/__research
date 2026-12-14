"""Joint unsplit Fourier support versus actual passage on the signed lift."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed, literal_score
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    BASE_ERROR, DEGREE, PRE_JOIN_FRACTION, REPAIR, conditioned_rate, log_bounds,
)
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, optimal_word
from one_marked_row_comparison_at_every_lifted_pivot import row_marks
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift, parameters_at_rate
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from recovering_signed_five_row_paths import recover_printed_junctions
from repeated_star_parities_in_the_signed_socket_lift import sizing


def loss(x=F(1, 4), y=F(1, 4), m=15):
    A = [comb(m, i)*x**i*(1-x)**(m-i) for i in range(m+1)]
    B = [comb(15, j)*y**j*(1-y)**(15-j) for j in range(16)]
    return sum(min(i, j)*a*b for i, a in enumerate(A) for j, b in enumerate(B))


def divergence(z):
    return sum((1+s*z)*log_bounds(1+s*z)[1] for s in (-1, 1))/2


def constants():
    beta = F(871, 100)
    mu = loss()
    margins = [beta/2*sum(F(comb(k, i), comb(15, i)*2*i*(2*i-1)) for i in range(1, k+1))
               -(mu-loss(m=15-k)) for k in range(16)]
    assert not margins[0] and min(margins[1:]) > F(16, 10000)
    print("minimum positive Bernstein slack", float(min(margins[1:])),
          "at k", margins.index(min(margins[1:])))
    delta = F(262026, 10**8)
    assert mu-F(45, 16)-F(60, 30000)-15*BASE_ERROR-4*REPAIR > delta
    M = F(DEGREE, 60)
    assert M == 59522
    rate = delta/beta-F(15, 4)/(M*beta*beta)
    assert rate > F(3, 10000)
    # Read the integer conditioning allowance at three base sizes.
    q, hi = conditioned_rate(DEGREE, PRE_JOIN_FRACTION)
    assert F(5, 10**12) < q <= hi < F(501, 10**14)
    for stars, groups in ((4, 120), (2**30, 120), (2**49, 60*2**49)):
        copies, length, budget = parameters_at_rate(stars, DEGREE, REPAIR, q, True, groups)
        P = stars*copies
        assert q*P >= 4+groups*(60*P+1).bit_length() and budget <= P*REPAIR
        for separated in (False, True):
            copies, length, budget = sizing(stars, groups, separated=separated)
            P = stars*copies
            assert q*P >= 6+groups*(60*P+1).bit_length() and budget <= P*REPAIR
    print("standard, disjoint and separated group checks at three sizes")
    assert F(3, 2)*hi*M < F(45, 10**8)
    assert rate-F(45, 10**8) > F(2995, 10**7)
    p = F(1, 98304**2+1)
    cap = F(1, 9600000000)
    assert p < cap and M*(cap-p)**2/(2*cap) > F(13, 10**11)
    assert sum(F(23**j, factorial(j)) for j in range(41)) > 1/cap
    assert 2*M*cap*24 < F(29762, 10**8)
    assert F(29762, 10**8)+F(1, 10**6)+F(3, 10**10)*log_bounds(F(2))[1] < F(29863, 10**8)
    print("exponent lower, two-mask upper, one-copy tail",
          float(rate), float(2*M*cap*24), float(M*(cap-p)**2/(2*cap)))
    # Check both previous sparse-state budgets with a typical retained kernel.
    assert (624-610-10)*F(1, 10**10) > F(3, 10**10)*log_bounds(F(2))[1]
    assert 150-2*61 > 624-610

    # Whole-star-only sign balance is insufficient.
    b = F(1, 50)
    one_orientation = loss((1-b)**2/4, (1+b)**2/4)
    paired = loss((1+b*b)/4, (1+b*b)/4)
    assert one_orientation < mu-beta*divergence(b) < mu < paired
    print("loss with whole vs independent reversals and proposed floor",
          float(one_orientation), float(paired), float(mu-beta*divergence(b)))
    # A coefficient below 8.6 need not work even with row reversals.
    b = F(89, 100)
    assert loss((1-b*b)/4) < mu-F(43, 10)*divergence(b)
    print("one-bank ratio lower", float(2*(mu-loss((1-b*b)/4))/divergence(b)))


def small_pools():
    # Full 1+1 row reversal orbit, unbiased signed socket quotas. Two clones
    # per site, each carries two labelled sockets of each sign.
    base = [(s, -2*s, 3*t, 4*t) for s, t in product((-1, 1), repeat=2)]
    job = SocketLift(base, 2, 4, rng=Random(131), by_sign=True)
    assert len(job.labels) == 8
    allbits = (1 << 8)-1
    laws = {}
    for g, ports in job.groups.items():
        start = job.clouds[abs(g)].start
        seq = [job.labels[i][j]-start for i, j in ports]
        assert sorted(seq) == [0, 0, 1, 1]
        for word in range(4):
            dist = Counter()
            for perm in permutations(seq):
                positions = sum((int((word >> x & 1) == (g < 0))) << i
                                for x, (i, _) in zip(perm, ports))
                dist[positions] += 1
            assert len(set(dist.values())) == 1
            assert len(dist) == comb(4, 2*word.bit_count())
            laws[g, word] = dist
    combined = {}
    for i in range(1, 5):
        for word in range(4):
            combined[i, word] = Counter({x | y: a*b for x, a in laws[i, word].items()
                                         for y, b in laws[-i, word].items()})

    complete = 0
    conditional = 0
    exact = Counter()
    for word in product(range(4), repeat=4):
        histogram = Counter({allbits: 1})
        for i, w in enumerate(word, 1):
            after = Counter()
            for mask, a in histogram.items():
                for x, b in combined[i, w].items():
                    after[mask & x] += a*b
            histogram = after
        assert sum(histogram.values()) == 24**8
        # Compute all eight signed groups' independent preconditioning
        # Bernoulli indicators via the exact per-pivot false probabilities.
        admit = F(1)
        for i, star in enumerate(base):
            failure = F(1)
            for j, x in enumerate(star):
                t = F(word[j].bit_count(), 2)
                failure *= t if x < 0 else 1-t
            admit *= (1-failure)**2
        event = F(3, 8)**(2*sum(x in (1, 2) for x in word))
        observed = F(histogram[0], 24**8)
        assert observed*event <= admit
        exact[observed] += 1
        complete += observed
        conditional += admit
    print("all 256 words, exact vs independent zero-loss probabilities",
          complete/256, conditional/256, len(exact))
    assert complete != conditional



def finite_rotation():
    # A 64-star sublist of a full 2^30 row-reversal orbit.
    base = []
    for s in range(32):
        for global_sign in (-1, 1):
            star = []
            for i in range(30):
                r = (-1)**(s & (i+1)).bit_count()*global_sign
                star.extend((r*(2*i+1), (-r if i < 15 else r)*(2*i+2)))
            base.append(tuple(star))
    gen = Random(9851)
    job = SocketLift(base, 4, 4, rng=gen, by_sign=True)
    stars = tuple(job.materialize())
    rows = ordinary_rows(stars)
    assert len(rows) == 7680
    assert set(Counter(u for row in rows for u in row[1:]).values()) == {2}
    marks = row_marks(rows, compiled=True)
    first_pivot = min(marks)
    S, T = marks[first_pivot]
    A = S + T
    signed_mark = [a for p, a, b in rows if abs(p) == first_pivot and abs(a) in A]
    assert len(signed_mark) == 2
    assert [tuple(sorted(map(abs, row[1:]))) for row in (rows[0], rows[15])] == [S, T]
    def target(coords):
        signs = [v for v in stars[0][1] if abs(v) in coords]
        assert len(signs) == len(coords)
        return 1 ^ (sum(x < 0 for x in signs) & 1)
    # Every other star's marginal stays uniform.
    assert all(not set(A).issubset(set(map(abs, slots))) for _, slots in stars[1:])
    assert all(not set(S).issubset(set(map(abs, slots))) for _, slots in stars[1:])

    # Exact conditional means after the first label is erased and the
    # other labels measured. The measured syndrome shift is removed.
    def orbit_mean(which):
        out = F(0)
        for i, j in product(range(15), repeat=2):
            weight = F(comb(14, i)*comb(14, j)*3**(28-i-j), 4**28)
            for x, y in product(range(4), repeat=2):
                bit = (x.bit_count()+(y.bit_count() if which == 4 else 0)) & 1
                if bit:
                    out += weight*min(i+(x == 0), j+(y == 0))/8
        return out
    baseline = loss()
    t = F(1, 98304)
    theta = 2*t/(1+t*t)
    gains = [theta*(baseline-orbit_mean(i)) for i in (2, 4)]
    assert gains[0] > gains[1] > 0
    print("expected old loss saved by two and four sites", *map(float, gains))

    # Search for a same-suffix boundary stress. Report the trial number.
    sites = sorted(v for cloud in job.clouds.values() for v in cloud)
    for attempt in range(1, 5001):
        suffix = {v: gen.randrange(2) for v in sites}
        suffix[S[0]] = 0
        def prefer(coords):
            return target(coords) ^ (sum(suffix[v] for v in coords) & 1)
        best = prefer(S)
        if prefer(A) == best:
            continue
        quantile = F(1, 2) + (1-2*best)*F(1, 2**18)
        def draw(coords, amount):
            cut = (1+(-1)**prefer(coords)*amount)/2
            return optimal_word(rows, {**suffix, S[0]: int(quantile >= cut)})
        candidates = [draw(mask, c) for mask, c in ((A, theta), (S, theta), (S, 0))]
        costs = [literal_score(rows, x) for x in candidates]
        if costs[0] >= 720 > costs[1] and costs[2] == costs[0]:
            break
    else:
        raise AssertionError("no boundary crossing")
    # Positive comparator on this deliberately easy signing.
    candidates.append(optimal_word(rows, {v: 0 for v in sites}))
    costs.append(literal_score(rows, candidates[-1]))
    assert not costs[-1]
    print("stress attempt, chosen quantile, costs", attempt, quantile, costs)
    for decorated in (False, True):
        packets = print_native(rows, decorated)[2]
        hidden, change = transformed([r for group in packets for r in group], gen)
        received, kind, mapping = recover_printed_junctions(hidden)
        assert kind == decorated
        # Translate the input assignments using the independent printing tape.
        scores = []
        for original, expected in zip(candidates, costs):
            word = {abs(change[x]): b ^ (change[x] < 0) for x, b in original.items()}
            assert literal_score(received, word) == expected
            full = _physical_word(hidden, received, kind, mapping, word, expected)
            scores.append(literal_score(hidden, full))
        assert costs == scores
        print("printed length and literal scores", len(hidden), scores)


if __name__ == "__main__":
    constants()
    small_pools()
    finite_rotation()
