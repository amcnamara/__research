"""Exact checks for microscopic finite energy, last marks, and earliest cycle witnesses."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

from cold_joint_cycle_scan import exp_minus_interval
from interior_selector_marginal import A, private


def clause_controls(selector, gate, literals):
    first, second, third = literals
    local = selector, 1-first, gate
    rows = [int(local != (t, v, 1-(t & v))) for t, v in product(range(2), repeat=2)]
    return (*rows, int(not gate or second or third))


def microscopic_checks():
    """Try every gate role, sign, and nonempty set of repeated source occurrences."""
    base = F(A+1, A)
    increments = {}
    pair_checks = 0
    for old, new in product(range(2), repeat=2):
        changes = set()
        for u, v in product(range(3), repeat=2):
            ratio = F(private(new)[u][v], private(old)[u][v])
            power = int(ratio > 1) - int(ratio < 1)
            assert ratio == base**power
            if v == 0:
                assert ratio == 1
            changes.add(power)
            pair_checks += 1
        increments[old, new] = changes

    rows = factors = 0
    for lits in product(range(2), repeat=3):
        for mask, t, g, pin in product(range(1, 8), range(2), range(2), range(2)):
            flipped = tuple(e ^ ((mask >> i) & 1) for i, e in enumerate(lits))
            old = (1, *clause_controls(t, g, lits))
            new = (pin, *clause_controls(t, g, flipped))
            pairs = list(zip(old, new))
            assert sum(i != j for i, j in pairs) <= 4*mask.bit_count()+1
            # Even if all repeated appearances count as just one incident clause,
            # fixing t and g permits at most two changed gate rows and one tail.
            assert sum(i != j for i, j in pairs[1:]) <= 3
            for powers in product(*(increments[pair] for pair in pairs)):
                assert abs(sum(powers)) <= 5
                factors += 1
            rows += 1
    for occurrences, repeats in product(range(1, 5), (1, 2, 4)):
        bound = (4*occurrences+1)*repeats
        delta = 1/(1+base**bound)
        for exponent in range(-bound, bound+1):
            odds = base**exponent
            assert min(1, odds)/(1+odds) >= delta
    return pair_checks, rows, factors


def passing(state, initial, clauses):
    return all((state ^ initial) & mask for mask in clauses)


def fixed_schedule(initial, clauses, schedule, n):
    """Propagate all marks under a state-dependent adversarial update, counting exactly."""
    all_raw = (1 << n) - 1
    law = Counter({(initial, 0, all_raw, False): 1})
    touched = 0
    union_bound = F(0)
    checks = 0
    for step, site in enumerate(schedule, 1):
        next_law = Counter()
        for (word, aux, forced, hit), count in law.items():
            for mark in range(4):
                x, y, f = word, aux, forced
                if site == n:
                    y = (mark + word.bit_count() + aux) % 3
                else:
                    bit = 1 << site
                    level = 1 + ((word & ~bit).bit_count() + aux + step + site) % 3
                    x = (word & ~bit) | (int(mark < level) << site)
                    initial_value = (initial >> site) & 1
                    certified = mark == (0 if initial_value else 3)
                    f = (forced & ~bit) | (int(certified) << site)
                assert not ((x ^ initial) & f)
                next_law[x, y, f, hit or passing(x, initial, clauses)] += count
        law = next_law
        if site < n:
            touched |= 1 << site
        total = 4**step
        no_certificate = sum(count for (_, _, forced, _), count in law.items()
                             if all(mask & ~forced for mask in clauses))
        possible = prod(1 - F(1, 4)**((mask & touched).bit_count()) for mask in clauses)
        assert F(no_certificate, total) == possible
        now = sum(count for (word, _, _, _), count in law.items() if passing(word, initial, clauses))
        ever = sum(count for (_, _, _, hit), count in law.items() if hit)
        union_bound += possible
        assert sum(law.values()) == total and F(now, total) <= possible
        assert possible <= (1-F(1, 4)**3)**len(clauses)
        assert F(ever, total) <= union_bound
        checks += 1
    return checks


def schedule_checks():
    n = 6
    schedules = ((0,1,2,3,4,5,6,2,3), (6,5,0,5,6,1,4,2,3),
                 (2,2,0,6,3,4,2,3,1), (4,6,6,0,3,5,1,2,4))
    groups = ((0b000111, 0b111000), (0b000101, 0b011010, 0b100000))
    return sum(fixed_schedule(word, clauses, s, n) for word, clauses, s
               in product((0, 0b110010, 0b011101, 0b111111), groups, schedules))


def cycle_witness(word, n):
    full = (1 << n)-1
    shifted = (word >> 1) | ((word & 1) << (n-1))
    twice = (shifted >> 1) | ((shifted & 1) << (n-1))
    return (word | shifted | twice) == full


def minimal_cover_count(n):
    h = (n+2)//3
    deficit = 3*h-n
    return F(n*comb(h+deficit-1, deficit), h)


def cover_checks():
    words = covers = 0
    for n in range(3, 19):
        h = (n+2)//3
        minimum = 0
        for x in range(1 << n):
            if cycle_witness(x, n):
                assert x.bit_count() >= h
                minimum += x.bit_count() == h
        assert minimum == minimal_cover_count(n)
        covers += minimum
        words += 1 << n
    return words, covers


def toy_conditional(state, site, n):
    """Heat bath on n literal pin pairs in a ring with ordinary bridge edges."""
    j, offset = divmod(site, 3)
    x, u, v = state[3*j:3*j+3]
    if offset == 0:
        return [private(1-value)[u][v] for value in range(2)]
    if offset == 1:
        previous_v = state[3*((j-1) % n)+2]
        return [private(1-x)[value][v] * (A + (previous_v == value)) for value in range(3)]
    next_u = state[3*((j+1) % n)+1]
    return [private(1-x)[u][value] * (A + (value == next_u)) for value in range(3)]


def earliest_scan(n):
    """Enumerate the full microscopic update law of a small ternary pin ring."""
    sites = 3*n
    h = (n+2)//3
    law = {(0,)*sites: F(1)}
    updates = 0
    for step in range(1, h+1):
        next_law = Counter()
        hit = F(0)
        for state, mass in law.items():
            current = sum(state[3*j] << j for j in range(n))
            for site in range(sites):
                weights = toy_conditional(state, site, n)
                normalizer = sites*sum(weights)
                for value, weight in enumerate(weights):
                    q = mass*weight/normalizer
                    raw = current
                    if site % 3 == 0:
                        bit = 1 << (site//3)
                        raw = (raw | bit) if value else (raw & ~bit)
                    if cycle_witness(raw, n):
                        hit += q
                    if step < h:
                        next_law[state[:site]+(value,)+state[site+1:]] += q
                    updates += 1
        if step < h:
            assert sum(next_law.values()) == 1 and hit == 0
        else:
            assert hit == minimal_cover_count(n)*factorial(h)/(2*sites)**h
        law = next_law
    return updates


def history_blocks():
    """Propagate a forced-cover prefix in every order, from nonzero ternary histories."""
    checks = 0
    for n in range(3, 10):
        h, sites = (n+2)//3, 3*n
        cover = tuple(range(0, n, 3))
        assert len(cover) == h and cycle_witness(sum(1 << x for x in cover), n)
        delta = F(A, 2*A+1)  # just one controlled factor per raw site in the toy
        for seed in range(18):
            start = tuple(v for j in range(n)
                          for v in ((j+seed) % 2, (j*j+seed) % 3, (j+seed//3) % 3))
            # Track masks separately because some raw sites may already be one.
            paths = {(0, start): F(1)}
            for _ in cover:
                following = Counter()
                for (used, state), mass in paths.items():
                    for j, x in enumerate(cover):
                        if used >> j & 1:
                            continue
                        site = 3*x
                        weights = toy_conditional(state, site, n)
                        prob = F(weights[1], sum(weights))
                        assert prob >= delta
                        new = state[:site]+(1,)+state[site+1:]
                        following[used | (1 << j), new] += mass*prob/sites
                paths = following
            assert sum(paths.values()) >= factorial(h)*(delta/sites)**h
            checks += 1
    return checks


def early_cover_rate():
    t = F(2, 5)
    lower_t, upper_t = exp_minus_interval(t)
    upper_4t = exp_minus_interval(4*t)[1]
    # Use exp(-16) as an upper bound on exp(-16.9) in the endpoint-error integral.
    error = upper_t*F(680, 169000) + t*exp_minus_interval(F(1))[1]**16
    assert error < F(28, 10000)
    g_lower = lower_t*(1-upper_4t)/4 - F(28, 10000)
    assert g_lower > F(13, 100) > F(1, 8)
    # The Poisson tail is negligible even after the two-site rounding loss.
    assert F(169000, 10000) > 1 and 1+1+F(1, 2) > 2
    return g_lower


def rotation_guards():
    """Charge each shared guard until the latest of differently timed cover updates."""
    layouts = shared = 0
    for n in range(3, 9):
        h = (n+2)//3
        rotations = [tuple((offset+i) % n for i in range(0, n, 3)) for offset in range(n)]
        assert all(cycle_witness(sum(1 << i for i in cover), n) for cover in rotations)
        for first in product(range(3), repeat=n):
            first_site = [(j+b) % n for j, b in enumerate(first)]
            counts = Counter(first_site)
            loads = [sum(counts[i] for i in cover) for cover in rotations]
            assert sum(loads) == n*h and min(loads) <= h
            selected = rotations[loads.index(min(loads))]
            # Units of 0.1 sweeps; guard ids for gates, clause selectors and pin selectors.
            latest, all_requests = {}, []
            separate = 0
            for slot, i in enumerate(selected):
                time = (1, 4, 2)[slot]
                gates = [(i-lag) % n for lag in range(3)]
                guards = {*gates, *(n+j for j in gates if first_site[j] == i), 2*n+i}
                assert len(guards) == 4+counts[i]
                all_requests.append((time, guards))
                separate += time*len(guards)
                for guard in guards:
                    latest[guard] = max(time, latest.get(guard, 0))
            simultaneous = sum(len(set().union(*(g for t, g in all_requests if t >= tick)))
                               for tick in range(1, 5))
            assert simultaneous == sum(latest.values()) <= separate
            assert (simultaneous < separate) == (3*h > n)
            shared += simultaneous < separate
            layouts += 1
    return layouts, shared


if __name__ == "__main__":
    tables, rows, powers = microscopic_checks()
    prefixes = schedule_checks()
    words, covers = cover_checks()
    updates = sum(earliest_scan(n) for n in range(3, 10))
    histories = history_blocks()
    rate = early_cover_rate()
    placements, sharing = rotation_guards()
    print(f"{tables} private ratios, {rows} signed gate/pin contexts, {powers:,} factor exponents.")
    print(f"{prefixes} exact adversarial schedule prefixes with mixed initial words and disjoint clauses.")
    print(f"{words:,} cyclic words and {covers} minimum covers; {updates:,} microscopic transitions "
          f"through the earliest hit at seven sizes.")
    print(f"{histories} history-dependent cover-block bounds on the ternary pin rings.")
    print(f"{placements:,} first-literal placements and rotated covers, including {sharing:,} "
          f"strict shared-guard savings; directed rational G(1) lower bound {float(rate):.8f}.")
