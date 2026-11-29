"""Check frozen-prior thermometry on all translations of the four-cell hot-weight audit."""

from collections import Counter
from fractions import Fraction as F
from math import log, sqrt
from random import Random

from check_correct_syndrome_thermal_weights import altered_cell_multiplicities
from cubic_fourier_accuracy import walsh
from included_rows_at_one_common_sat_temperature import GRID_BITS, GRID_SIZE, grid_weight
from thermometry_under_translations_of_one_site_prior import (
    frame_mean, translated_frame, translated_included_row_trial, translated_thermal_estimate,
    translation_budget,
)


def all_correlations(left, right):
    """Unnormalized integer XOR correlations on the exact quotient site group."""
    assert len(left) == len(right) and len(left) & (len(left)-1) == 0
    coefficients = [u*v for u,v in zip(walsh(left),walsh(right),strict=True)]
    results = walsh(coefficients)
    assert all(v % len(left) == 0 for v in results)
    return [v // len(left) for v in results]


def four_cell_translations():
    outcomes, bad, good, proposal = altered_cell_multiplicities()
    size, m = 8**4, 24
    def digits(word):
        return tuple((word >> (3*i)) & 7 for i in range(4))
    costs = [sum(sum(outcomes[v]) for v in digits(x)) for x in range(size)]
    density = [proposal.get(digits(x),0) for x in range(size)]
    cold = [256**(m-loss) for loss in costs]
    correlation = all_correlations(density,cold)
    for g in (0,1,37,500,4095):
        assert correlation[g] == sum(density[x]*cold[x^g] for x in range(size))
        assert sum(density[x^g]*cold[x^g] for x in range(size)) == correlation[0]
    # Use a single exact denominator for the likelihood ratios and both side conditions.
    base = sum(cold)
    assert sum(correlation) == size*base and 0 < min(correlation) <= max(correlation) <= 2*base
    collision = F(sum(v*v for v in density),size)
    effective = F(sum(v*v for v in correlation),size*base**2)
    assert 1 <= effective <= collision <= 2
    hot_tv = F(sum(abs(v-1) for v in density),2*size)
    assert sum(abs(v-base) for v in correlation) <= 2*size*base*hot_tv
    hit = sum(2*v >= base for v in correlation)
    assert hit >= size/(4*collision)
    beta_m = log(256)*m
    def risk(mass):
        return (log(256)*m+log(size)-log(mass))/beta_m
    truth, false = risk(base), risk(correlation[0])
    assert truth < .063 and false > .315
    scores = [risk(n) for n in correlation]
    mean = sum(scores)/size
    assert 0 <= mean-truth <= hot_tv/(1-256.0**(-m))
    assert abs(mean-truth-sum(log(base/v) for v in correlation)/(size*beta_m)) < 1e-13
    entropy = sum(v*log(v) for v in density if v)/size
    convolved_entropy = sum((v/base)*log(v/base) for v in correlation)/size
    influence = 12*3**2/(2*m*m)
    assert convolved_entropy <= entropy and mean-truth+convolved_entropy/beta_m <= sqrt(influence*convolved_entropy)
    autocorrelation = all_correlations(density,density)
    stabilizer = sum(v == autocorrelation[0] for v in autocorrelation)
    frame_information = log(size/stabilizer)
    assert abs(false-mean) <= sqrt(influence*frame_information)
    for bits in (0,1,3,7,12):
        tracked = sum(scores[g ^ (g & ((1<<bits)-1))] for g in range(size))/size
        assert abs(tracked-mean) <= sqrt(influence*bits*log(2)) + 1e-10
    cut = 1 / 8  # use the common integer collision bound 2
    corrupted = scores.copy()
    for i in range(int(size*cut/8)):
        corrupted[i] = -1 if i%2 else 2
    trimmed = sorted(corrupted)[int(size*cut/2)-1]
    assert truth-log(8/cut)/beta_m <= trimmed <= truth+log(2)/beta_m
    # The Gibbs kernel is normalized at every frame by a bounded monotone loss curve.
    maximum_grid_error = 0
    for g in (0,1,37,500,4095):
        counts = Counter()
        for x, mult in enumerate(density):
            counts[costs[x^g]] += mult
        grid_sum = 0
        for j in range(GRID_SIZE):
            w = float(grid_weight(j))
            terms = [(loss, mult*w**loss) for loss,mult in counts.items()]
            grid_sum += sum(loss*p for loss,p in terms)/(m*sum(p for _,p in terms))
        maximum_grid_error = max(maximum_grid_error, abs(grid_sum/GRID_SIZE-scores[g]))
    assert maximum_grid_error < .000123
    return (bad, good, hot_tv, float(collision), float(effective), hit, (truth,false,mean,trimmed),
            maximum_grid_error, (entropy,convolved_entropy,stabilizer,frame_information))


def check_grid_center():
    # Clear both denominators before raising to the power 2J.
    den = 1 << GRID_BITS
    for j in range(GRID_SIZE):
        weight = grid_weight(j)
        n = weight.numerator * (den//weight.denominator)
        exact = 1 << (2*GRID_SIZE*GRID_BITS-8*(2*j+1))
        assert (n-1)**(2*GRID_SIZE) <= exact <= (n+1)**(2*GRID_SIZE)
    discrepancy = 1/(2*GRID_SIZE)+256/(den*log(256))
    assert discrepancy < .000123
    return discrepancy


def reader_controls():
    rng = Random(665912)
    rows = (3,5,6)
    calls = set()
    def read(toggles,address,weight):
        assert toggles.bit_count()%2 == 0 and 0 <= address < 3 and F(1,256) <= weight <= 1
        calls.add((toggles,address))
        return F(1,8)
    expected_frames = {0,3,5,6}
    assert {translated_frame(rows,3,rng) for _ in range(100)} == expected_frames
    assert frame_mean(rows,3,70,rng,read) == .125
    assert translated_thermal_estimate(rows,3,1,.4,.4,rng,read) == .125
    assert len(calls) == 12 and translated_thermal_estimate((),3,1,.4,.4,rng,read) == 0
    bound = []
    def bind(records):
        assert len(records) == 4 and all(sign in (0,1) for _,sign in records)
        bound.append(records)
        def reply(toggles,address,weight):
            assert 0 <= toggles < 16 and address < 4 and 0 < weight <= 1
            return F(1,8)
        return reply
    for _ in range(20):
        assert translated_included_row_trial((3,5,6,1,2,4),41,3,rng,bind,F(1,5)) == F(1,8)
    assert len(bound) == 20
    frames,trials,rank = translation_budget(3,.01,.05)
    assert (rank-1)*24 < frames <= rank*24 and trials > 1
    yes, no = .120192310, .123048725
    allowance = .0012+.000123+.000020+.000035+.000005+2e-9
    assert yes+allowance < .12162 < no-allowance
    return len(calls), frames, trials, rank, allowance


if __name__ == "__main__":
    print("Four-cell classes, hot TV/collision, convolution collision, good frames, risks and grid error",
          four_cell_translations(), flush=True)
    print("Certified full midpoint-table discrepancy", check_grid_center(), flush=True)
    print("Fixed-carrier callback and clean decision margins", reader_controls(), flush=True)
