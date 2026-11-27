"""Exact controls for local failed-ternary feedback on signed implication chains."""

from fractions import Fraction as Q
from itertools import product


def rows(levels):
    dummy = 2*(levels+1)
    bottom = (0, 1, dummy)
    clauses = [(bottom, mask, True) for mask in range(1, 8)]
    for level in range(1, levels+1):
        for head in (2*level, 2*level+1):
            clauses.append(((head, 2*level-2, 2*level-1), 1, False))
    return clauses


def local(word, sites):
    return sum(((word >> i) & 1) << j for j, i in enumerate(sites))


def weight(word, levels, ratio):
    return sum(ratio**i*(2-((word >> (2*i)) & 3).bit_count()) for i in range(levels+1))


def chain_checks():
    drift_checks = signed_checks = 0
    for levels in (1, 2, 3):
        sites = 2*levels+3
        size = 1 << sites
        clauses = rows(levels)
        for gauge in (0, size-1, size//3, size//5):
            solutions = []
            for x in range(size):
                failing = [c for c, f, _ in clauses if local(x, c) == (f ^ local(gauge, c))]
                if not failing:
                    solutions.append(x)
            assert solutions == [gauge]
            signed_checks += size
        for x in range(size):
            for scope, forbidden, bottom in clauses:
                if local(x, scope) != forbidden:
                    continue
                for ratio in (Q(3, 2), Q(2)):
                    vals = [weight(x ^ (1 << site), levels, ratio) for site in scope]
                    current = weight(x, levels, ratio)
                    if bottom:
                        assert all(v <= current+2 for v in vals)
                    else:
                        head_chance = 1/(ratio+1)
                        for left_share in (Q(0), Q(1, 4), Q(1)):
                            updated = head_chance*vals[0]+(1-head_chance)*(
                                left_share*vals[1]+(1-left_share)*vals[2])
                            assert updated == current
                    drift_checks += 1
                # Independent near-critical upper bound, using the actual false rows.
                def distance_potential(word):
                    distance = word.bit_count()
                    return distance*(2*sites-distance)
                if bottom:
                    bit = next(i for i in scope if x & (1 << i))
                    next_mean = distance_potential(x ^ (1 << bit))
                else:
                    probs = (Q(1, 2), Q(1, 4), Q(1, 4))
                    next_mean = sum(p*distance_potential(x ^ (1 << i)) for i, p in zip(scope, probs))
                assert next_mean <= distance_potential(x)-1
                drift_checks += 1
    return drift_checks, signed_checks


def finite_horizon():
    """Exact Bellman optimum over full-information scheduling and arbitrary bottom resets."""
    levels, horizon = 2, 3
    bits = 2*levels+3
    size = 1 << bits
    maximum = weight(0, levels, 2)
    best = [Q(x == 0) for x in range(size)]
    comparisons = 0
    for steps in range(1, horizon+1):
        new = []
        for x in range(size):
            choices = [best[x]]
            for scope, f, bottom in rows(levels):
                if local(x, scope) != f:
                    continue
                if bottom:
                    for pattern in range(8):
                        delta = sum(((pattern >> j) & 1) << i for j, i in enumerate(scope))
                        choices.append(best[x ^ delta])
                else:
                    # Compare single uniform flips, full random resampling, and a correlated flip.
                    choices.append(sum(best[x ^ (1 << i)] for i in scope)/3)
                    choices.append(sum(best[x ^ sum(((pat >> j) & 1) << i for j, i in enumerate(scope))]
                                       for pat in range(8))/8)
                    choices.append(best[x ^ sum(1 << i for i in scope)])
            new.append(max(choices))
            assert new[-1] <= Q(weight(x, levels, 2)+2*steps, maximum)
            comparisons += 1
        best = new
        assert sum(best)/size <= Q(1, 2)+Q(2*steps, maximum)
    return comparisons


def coupled_moments():
    """Optimal shared choice of a block and a false clause, over one test."""
    levels, size = 1, 32
    endpoint = [int(x == 0) for x in range(size)]
    best = []
    for x in range(size):
        choices = [Q(endpoint[x])]
        for scope, f, bottom in rows(levels):
            if local(x, scope) != f:
                continue
            if bottom:
                cleared = x & ~sum(1 << i for i in scope)
                choices.append(Q(endpoint[cleared]))
            else:
                choices.append(Q(sum(endpoint[x ^ (1 << i)] for i in scope), 3))
        best.append(max(choices))
    p = Q(1, 2)+Q(2, weight(0, levels, 2))
    comparisons = 0
    for u, v in product((0, 1, 3, 7), repeat=2):
        # Scores (1+u I_1)(1+v I_2) have nonnegative coefficients on all subsets.
        total = Q(0)
        for x, y in product(range(size), repeat=2):
            total += max((1+u*best[x])*(1+v*endpoint[y]),
                         (1+u*endpoint[x])*(1+v*best[y]))
            comparisons += 1
        assert total/size**2 <= (1+u*p)*(1+v*p)
    return comparisons


def tilt_checks():
    compared = 0
    for t in (Q(1, 5), Q(3, 4), Q(15, 16), Q(1)):
        distance_squared = 1-((1+t)**2/(2*(1+t*t)))**3
        for f in range(8):
            v = [(1+t)**(3-h)*(t-1)**h for h in ((x ^ f).bit_count() for x in range(8))]
            norm = sum(a*a for a in v)
            for x, flip in product(range(8), range(8)):
                p = [v[x]*v[y]/norm for y in range(8)]
                # Explicit joint distribution of recorded outcome and repaired Walsh word.
                passing = [(int(y == x)-p[y])**2 for y in range(8)]
                failing = [p[y ^ flip]**2 for y in range(8)]
                assert sum(passing)+sum(failing) == 1
                prob_ideal = failing[f ^ flip] if x == f else passing[x]
                assert 1-prob_ideal <= 2*distance_squared
                compared += 1
    return compared


def reset_and_deletion():
    controls = orientation_checks = 0
    # A coherent GHZ reset on a false row has equal flip marginals, as does
    # a coherent W state. Neither distribution is three independent flips.
    f = 1
    for amplitudes in ((3, 0, 0, 0, 0, 0, 0, -4), (0, 1, -1, 0, 1, 0, 0, 0)):
        norm = sum(a*a for a in amplitudes)
        flips = [sum(a*a for mask, a in enumerate(amplitudes) if (mask >> i) & 1) for i in range(3)]
        assert len(set(flips)) == 1
        def score(word):
            return 2*(not word & 1)+(not word & 2)+(not word & 4)
        assert sum(a*a*score(f ^ mask) for mask, a in enumerate(amplitudes)) == norm*score(f)
        controls += 1
    sharp = False
    for den in range(1, 16):
        for a in range(den+1):
            for b in range(den-a+1):
                weights = (a, b, den-a-b)
                removed = min(range(3), key=lambda i: weights[i])
                for truth in range(8):
                    inward = sum(p for i, p in enumerate(weights) if truth & (1 << i))
                    retained = bool(truth & ~(1 << removed))
                    assert 3*inward <= den or retained
                    sharp |= 3*inward == den and not retained and truth != 0
                    orientation_checks += 1
    assert sharp
    # Seven proper clauses pin 000. Tie-breaking uniform probabilities by dropping
    # the first slot loses the unique witness even though every inward mass is >=1/3.
    assert [x for x in range(8) if all(x != f for f in range(1, 8))] == [0]
    assert not any(all((x ^ f) & 6 for f in range(1, 8)) for x in range(8))
    return controls, orientation_checks


def coherent_tilt_control():
    # A fourth wire is untouched and weights the external chain factor. Evaluate
    # both observed branches on a signed entangled input before summing the masses.
    checked = 0
    forbidden = 1
    for seed in range(5):
        state = [Q((seed*x*x+3*x+2) % 11-5) for x in range(16)]
        norm = sum(a*a for a in state)
        factors = [(1+2*(not x & 1)+(not x & 2)+(not x & 4))*(1+2*bool(x & 8))
                   for x in range(16)]
        original = sum(a*a*f for a, f in zip(state, factors))/norm
        for t in (Q(1), Q(99, 100), Q(2, 3), Q(1, 5)):
            v = [(1+t)**(3-h)*(t-1)**h for h in ((x ^ forbidden).bit_count() for x in range(8))]
            vn = sum(a*a for a in v)
            result = Q(0)
            for off in (0, 8):
                projection = sum(state[off+x]*v[x] for x in range(8))
                for x in range(8):
                    passing = state[off+x]-projection*v[x]/vn
                    result += factors[off+x]*passing**2
                # Coherent (3|f>-4|complement f>)/5 reset has equal flip marginals.
                reset_mean = Q(9*factors[off+forbidden]+16*factors[off+(forbidden ^ 7)], 25)
                result += reset_mean*projection**2/vn
            result /= norm
            d_squared = 1-v[forbidden]**2/vn
            assert (result-original)**2 <= 16*d_squared*max(factors)**2
            if t == 1:
                assert result == original
            checked += 1
    return checked


if __name__ == "__main__":
    drift, signed = chain_checks()
    resets, orientations = reset_and_deletion()
    print(f"Verified {signed} signed assignments, {drift} row-drift bounds, "
          f"and {finite_horizon()} optimal finite-horizon success bounds.")
    print(f"Verified {coupled_moments()} joint choices for two-block moment bounds.")
    print(f"Verified {tilt_checks()} finite-tilt outcome distributions, "
          f"{resets} coherent reset marginals, {coherent_tilt_control()} coherent "
          f"potential comparisons and {orientations} deletion checks.")
