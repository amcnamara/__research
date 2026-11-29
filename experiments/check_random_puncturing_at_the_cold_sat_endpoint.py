"""Exact punctured dependency sums, affine draws, and cold-cell decision margins."""

from fractions import Fraction as F
from math import prod, sqrt

from check_genuine_hot_sat_rows_and_one_cold_temperature import ln
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight


def dependency_masks(rows):
    sums = [0]
    for row in rows:
        sums.extend([value ^ row for value in sums])
    return [address for address, value in enumerate(sums) if value == 0]


def enumerator(dependencies, activities, signing=0):
    return sum((-1)**((d & signing).bit_count()) *
               prod(t for j, t in enumerate(activities) if d >> j & 1)
               for d in dependencies)


def puncture_checks():
    w = grid_weight(COLD_CELL)
    cold = (1-w)/(1+w)
    keep = F(19, 20)
    omitted = F(1, 20)
    effective = keep*cold + (1-keep)*omitted
    assert keep*cold < effective < F(94738, 100000)
    signed_tests = configurations = 0
    for rows in ((3, 5, 6), (3, 5, 6, 3), (1, 2, 4, 7)):
        m = len(rows)
        deps = dependency_masks(rows)
        for low in (F(0), omitted):
            # Allow address-dependent omitted activities below the envelope.
            lows = [low*F(j+1, m) for j in range(m)]
            effective_rows = [keep*cold + (1-keep)*t for t in lows]
            sums = [F(0)] * (1 << m)
            for selected in range(1 << m):
                count = selected.bit_count()
                probability = keep**count * (1-keep)**(m-count)
                activity = [cold if selected >> j & 1 else t for j, t in enumerate(lows)]
                for h in range(1 << m):
                    sums[h] += probability * enumerator(deps, activity, h)
                configurations += 1
            for h, value in enumerate(sums):
                assert value == enumerator(deps, effective_rows, h)
                assert abs(value-1) <= enumerator(deps, [effective]*m)-1
                signed_tests += 1
    # If duplicate rows are always kept or dropped together, keeping each
    # with the same marginal probability no longer gives the iid formula.
    correlated = 1 + keep*cold**2 + (1-keep)*omitted**2
    independent = 1 + effective**2
    assert correlated-independent == keep*(1-keep)*(cold-omitted)**2 > 0
    return signed_tests, configurations, float(effective), float(correlated-independent)


def erase_given_site(joint, errors, weights):
    """Apply the inverse correct-row rotations to joint amplitudes in place."""
    amplitude = [[sqrt(float(p)) for p in row] for row in joint]
    for x, error in enumerate(errors):
        for i, w in enumerate(weights):
            if error >> i & 1:
                continue
            c, s = sqrt(float(w)), sqrt(float(1-w))
            for k in range(len(joint)):
                if k >> i & 1:
                    continue
                other = k | (1 << i)
                a, b = amplitude[k][x], amplitude[other][x]
                amplitude[k][x], amplitude[other][x] = c*a+s*b, c*b-s*a
    return amplitude


def affine_checks():
    # Dependent rows and opposing signs exercise the incompatible-set exit.
    rows, sites = (3, 5, 6, 3), 8
    m = len(rows)
    deps = dependency_masks(rows)
    w = grid_weight(COLD_CELL)
    cold = (1-w)/(1+w)
    checks = fallback_branches = 0
    maximum_residual = maximum_distance = 0.0
    for active in (0, 1, 3, 7, 15):
        for low in (F(0), F(1, 20)):
            ts = [cold if active >> j & 1 else low for j in range(m)]
            ws = [(1-t)/(1+t) for t in ts]
            excess = enumerator(deps, ts)-1
            for h in range(1 << m):
                errors = [h ^ sum(((x & r).bit_count() % 2) << j for j, r in enumerate(rows))
                          for x in range(sites)]
                masses = [prod(wj for j, wj in enumerate(ws) if e >> j & 1) for e in errors]
                partition = sum(masses)
                physical = [mass/partition for mass in masses]
                assert partition/sites == prod((1+wj)/2 for wj in ws)*enumerator(deps, ts, h)
                exact, proposed = [], []
                for k in range(1 << m):
                    offered = prod(t if k >> j & 1 else 1-t for j,t in enumerate(ts))
                    fits = [x for x,e in enumerate(errors) if not k & e]
                    fallback_branches += bool(offered and not fits)
                    feasible = fits or list(range(sites))
                    proposed.append([offered/len(feasible) if x in feasible else F(0)
                                     for x in range(sites)])
                    conditional = []
                    for x, e in enumerate(errors):
                        selection = prod(1-wj if k >> j & 1 else wj
                                         for j, wj in enumerate(ws) if not (e >> j & 1))
                        conditional.append(physical[x]*selection if not (k & e) else F(0))
                    exact.append(conditional)
                assert [sum(joint[x] for joint in exact) for x in range(sites)] == physical
                tv = sum(abs(p-q) for a,b in zip(exact, proposed)
                         for p,q in zip(a,b))/2
                site_tv = sum(abs(physical[x]-sum(row[x] for row in proposed))
                              for x in range(sites))/2
                assert site_tv <= tv and (excess >= 1 or tv <= excess/(1-excess))
                ideal = erase_given_site(exact, errors, ws)
                candidate = erase_given_site(proposed, errors, ws)
                assert max(abs(ideal[0][x]-sqrt(float(physical[x]))) for x in range(sites)) < 2e-14
                assert max(abs(v) for row in ideal[1:] for v in row) < 2e-14
                inner = sum(sqrt(float(p))*a for p,a in zip(physical, candidate[0]))
                distance2 = max(0., 1-inner**2)
                assert distance2 <= 2*float(tv)+2e-14
                residual = sum(v*v for row in candidate[1:] for v in row)
                maximum_distance = max(maximum_distance, sqrt(distance2))
                maximum_residual = max(maximum_residual, residual)
                checks += 1
    assert fallback_branches and maximum_residual > .1
    return checks, fallback_branches, maximum_distance, maximum_residual


def high_density_bounds():
    alpha = F(998, 1000)
    c_lo, c_hi = (F(26, 25)*alpha + F(k, 10**6) for k in (-2, 2))
    deleted = F(2, 10**8)
    w, s = grid_weight(COLD_CELL), F(3, 2)
    log_two_hi, beta_hi = ln(2)[1], ln(1/w)[1]
    assert 2*c_hi*F(97, 100)**28 < 1
    assert 60*c_lo*F(97, 100)**30/2 > 12
    assert c_lo*ln(F(197, 100))[0] > log_two_hi
    assert F(10, 27)**12 < F(7, 10**6)
    # Conditional on the raw selection, the actual shell count and socket
    # upper count can differ by (c_hi-c_lo)N. Normalize by retained rows.
    bound = ((F(7, 10**6)+(c_hi-c_lo)*log_two_hi)/(c_lo*(1-deleted))
             + (F(1, 10**7)+deleted)*beta_hi/(1-deleted) + F(1, 10**7)*beta_hi)
    tail = ln(s)[0]/10000-bound
    assert bound < F(1064, 10**8) and tail > F(299, 10**7)
    b = F(26, 10000)+deleted
    hit = F(5035, 10000)
    divergence = b*ln(b/(1-hit))[0]+(1-b)*ln((1-b)/hit)[0]
    no_exponent = divergence-log_two_hi/c_lo
    assert no_exponent > F(31, 100000)
    margins = []
    for q, tolerance, threshold in ((F(0), F(12, 10000), F(135, 100000)),
                                    (F(1, 1025), F(7, 10000), F(182, 100000))):
        a, b1 = (1-s*w)/(1+s*w), (s-w)/(s+w)
        endpoint_power = (1+a)**(q.denominator-q.numerator)*(1-b1)**q.numerator
        assert F(197, 100)**q.denominator < endpoint_power < 2**q.denominator
        slope = (1-q)*a/(1+a)-q*b1/(1-b1)
        assert 2*F(197, 100)*slope > (1-q)*a-q*b1 > 0
        yes_gap = threshold-(q+F(101, 10**6)+tolerance)
        no_gap = F(26, 10000)-tolerance-threshold
        assert yes_gap > 0 and no_gap > 0
        margins.append((float(yes_gap), float(no_gap)))
    return float(bound), float(tail), float(no_exponent), margins


if __name__ == "__main__":
    print("Signed enumerators, puncture masks, effective activity, correlated excess",
          puncture_checks())
    print("Affine and coherent cases, positive-mass fallback exits, worst finite trace distance and residual",
          affine_checks())
    print("High-density log allowance, YES and NO exponents, clean/noisy threshold slack",
          high_density_bounds())
