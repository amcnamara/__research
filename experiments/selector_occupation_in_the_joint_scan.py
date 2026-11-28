"""Finite checks for the two selector occupation bounds in the microscopic scan."""

from fractions import Fraction as F
from itertools import product
from math import prod

from correlated_bond_information import log_bounds
from native_loss_after_pin_reversal import body, trailing_rows


BETA = F(1, 450)
DECAY = 1 - BETA/6


def constants():
    # e^x <= 1/(1-x) for 0 <= x < 1. On [0,1], e^x-1 <= (e-1)x < 2x.
    z = F(1, 64)
    passive_rate = 3/(1-3*z) + 1/(1-z)
    assert passive_rate < F(4164, 1000)
    assert z*(F(21, 100)-passive_rate/20) > F(1, 40000)
    assert 1-3*(F(1, 25)+F(21, 100)) == F(1, 4)
    assert F(1, 20)-F(8, 256) == F(3, 160)
    assert F(27, 10)**4 > 50
    assert (F(49, 50) * F(341, 342)**2)**2 > F(15, 16)
    assert F(27, 10)**8 > 2500
    certain = F(9996, 10000)**2 * F(341, 342)**4
    assert 1-F(17, 15)*certain < -F(1, 10)-F(1, 64)
    assert -1+F(13, 15)*certain > -F(4, 25)+F(1, 64)
    drift = 5*(BETA/1000)/(1-DECAY)
    assert drift == F(3, 100)
    assert F(1, 4)/(1-8*BETA/6) + drift + F(4, 20) < F(481, 1000)


def violation_mask(selector, first, second, third, gate):
    guard = (selector, 1-first, gate)
    rows = [guard == (t, v, 1-(t & v)) for t, v in product(range(2), repeat=2)]
    return (*rows, bool(gate and not (second or third)))


def passive_rows():
    cases = 0
    for literals in product(range(2), repeat=3):
        assert not any(violation_mask(0, *literals, 0))
        assert any(violation_mask(0, *literals, 1))
        for selector, position in product(range(2), range(3)):
            flipped = list(literals)
            flipped[position] ^= 1
            before = violation_mask(selector, *literals, 0)
            after = violation_mask(selector, *flipped, 0)
            assert (before != after) == bool(selector and position == 0)
            cases += 1
    # A passive pin favors zero, and an active pin is true at both raw values.
    for selector in range(2):
        assert ((selector or 1) != (selector or 0)) == (not selector)
    return cases


def contact_tables():
    events = overlaps = 0
    for n in (3, 6):
        orders = product(range(3), repeat=n) if n == 3 else [(0,)*n, (2, 1, 0)*2]
        for order in orders:
            scopes = [tuple((j+k) % n for k in range(3)) for j in range(n)]
            first = [row[k] for row, k in zip(scopes, order)]
            for mask in range(1 << (2*n)):
                on = {k for k in range(2*n) if mask >> k & 1}
                active_clauses = {j for j in range(n) if n+j in on}
                passive_charges = [int(i in on or any(first[j] == i for j in active_clauses))
                                   for i in range(n)]
                passive_charges.extend(3*int(j in active_clauses) for j in range(n))
                inactive_contacts = [i not in on or any(i in row and n+j not in on
                                     for j, row in enumerate(scopes)) for i in range(n)]
                inactive_contacts.extend(n+j not in on for j in range(n))
                assert passive_charges.count(3) == len(active_clauses)
                assert passive_charges.count(1) <= len(on)
                assert sum(inactive_contacts) <= 4*(2*n-len(on))
                # For a singleton active selector at most one unit clock is charged.
                # A single inactive clause has exactly three raw contacts and one gate.
                if len(on) == 1:
                    assert sum(passive_charges) == (4 if active_clauses else 1)
                if len(on) == 2*n-1:
                    assert sum(inactive_contacts) == (4 if len(active_clauses) < n else 1)
                events += 2*n
                overlaps += passive_charges.count(1) < len(on)
    return events, overlaps


def check_intervals():
    """Follow a named repair, allowing an adversarial value at every flagged update."""
    n = 3
    clauses = trailing_rows(n)
    values = {(x, g): body(clauses, x, g) for x, g in product(range(8), repeat=2)}
    counts = {state: mask.bit_count() for state, mask in values.items()}
    checked = spoiled = 0
    for (raw, gate), mask in values.items():
        if not mask:
            continue
        start = counts[raw, gate]
        j = next(c for c in range(n) if mask & (31 << (5*c)))
        first = clauses[j][0]
        correct = 1-((raw >> first) & 1)
        # Other raw sites stay fixed. One other gate may update before, between,
        # or after the two scheduled repair clocks. Inactive contacts can change
        # at each event, with independent anomaly flags.
        for position in range(3):
            schedule = [(False, 0, 1), (True, j, correct)]
            schedule.insert(position, (True, (j+1) % n, 0))
            for flags in product(range(4), repeat=3):
                x, g = raw, gate
                bad = contacts = 0
                for (is_gate, site, tied), flag in zip(schedule, flags):
                    bad += bool(flag & 1)
                    contacts += bool(flag & 2)
                    old = g if is_gate else x
                    alternatives = [(old & ~(1 << site)) | (v << site) for v in (0, 1)]
                    states = [(x, a) if is_gate else (a, g) for a in alternatives]
                    losses = [counts[state] for state in states]
                    chosen = tied if losses[0] == losses[1] else losses.index(
                        max(losses) if flag else min(losses))
                    x, g = states[chosen]
                end = counts[x, g]
                assert end <= start - 1 + 4*(contacts+bad)
                assert end <= DECAY*start + 4*(contacts+bad)
                spoiled += end >= start
                checked += 1
    return checked, spoiled


def weighted_paths():
    """Integrate contact rates over half-interval excursions and unroll the recurrence."""
    n, gamma = 2000000, F(1, 4)
    alpha = BETA*gamma/1000
    paths = small = rare = 0
    for marks in product(range(7), repeat=4):
        loads = []
        counts = []
        value = 2*n
        for j, mark in enumerate(marks):
            # Two successive nonnegative inactive populations, including both
            # the all-active interval and concentrated bursts of contacts.
            first, second, contacts = ((0,0,0),(1,0,0),(0,2,1),(2,2,3),
                                       (n//30,0,n//50),(0,n//10,n//5),(1,0,n//40))[mark]
            occupation = F(first+second, 2)
            loads.append(occupation)
            counts.append(contacts)
            value = DECAY*value + 5*alpha*n + 4*contacts - j
        weights = [DECAY**i for i in reversed(range(len(marks)))]
        occupation = sum(w*i for w, i in zip(weights, loads))
        contacts = sum(w*k for w, k in zip(weights, counts))
        estimate = 2*n*DECAY**len(marks) + 5*alpha*n*sum(weights) + 4*contacts
        assert estimate - value == sum(j*w for j, w in enumerate(weights))
        if occupation <= gamma*n/256:
            assert 8*occupation <= gamma*n/32
            if contacts > gamma*n/20:
                assert contacts - 8*occupation > F(3, 160)*gamma*n
                rare += 1
            small += 1
        paths += 1
    assert 0 < rare < small < paths
    return paths, small, rare


def holding_time_checks():
    """Compare the exact holding-time transform to the discrete occupation bound."""
    sites, selectors = 24, 6
    checked = 0
    for epsilon in (F(1, 8), F(1, 3), F(3, 4)):
        tilt = epsilon*sites/(2*selectors)
        for populations in product((0, 1, 3, selectors), repeat=3):
            mean = F(sum(populations), sites)
            transform = prod(1/(1-tilt*value/sites) for value in populations)
            log_upper = log_bounds(transform)[1]
            assert log_upper <= tilt*mean/(1-epsilon/2)
            if mean:
                limit = mean/(1-epsilon)
                assert tilt*limit-log_upper >= epsilon**2*sites*limit/(4*selectors)
            checked += 1
    return checked


def untouched_window_checks():
    """Enumerate rolling occupation and perturb one future site choice at a time."""
    means = changes = tight = 0
    for sites in (2, 3, 4):
        p = F(sites-1, sites)
        for active in range(1 << sites):
            paths = {}
            for updates in product(range(sites), repeat=3):
                live = active
                counts = [live.bit_count()]
                for site in updates:
                    live &= ~(1 << site)
                    counts.append(live.bit_count())
                paths[updates] = counts
            for k in range(1, 5):
                for width in range(1, k+1):
                    totals = {path: sum(row[k-width:k]) for path, row in paths.items()}
                    mean = F(sum(totals.values()), sites*len(totals))
                    assert mean == active.bit_count()*p**(k-width)*(1-p**width)
                    means += 1
                    for path, total in totals.items():
                        for i, old in enumerate(path):
                            for new in range(old+1, sites):
                                modified = path[:i]+(new,)+path[i+1:]
                                difference = abs(total-totals[modified])
                                assert difference <= width  # normalized sensitivity <= width/S
                                tight += difference == width
                                changes += 1
    assert tight > 0
    return means, changes, tight


def stopped_histories():
    """Condition explicitly on a stopped prefix and its labeled active set."""
    sites, k, width = 3, 5, 3
    laws = {}
    for path in product(range(sites), repeat=3+k-1):
        live = 0
        for t, i in enumerate(path[:3], 1):
            live ^= 1 << i
            if i == 0 or t == 3:  # stop at the first visit to zero, truncated at three
                break
        key = path[:t], live
        total = 0
        for h in range(k):
            if h >= k-width:
                total += live.bit_count()
            if h+1 < k:
                live &= ~(1 << path[t+h])
        mass, count = laws.get(key, (0, 0))
        laws[key] = mass+total, count+1
    p = F(sites-1, sites)
    for (prefix, active), (total, count) in laws.items():
        assert count == sites**(3+k-1-len(prefix))
        assert F(total, sites*count) == active.bit_count()*p**(k-width)*(1-p**width)
    return len(laws)


def occupation_endpoints():
    """Bracket w+log[(152/5)(1-exp(-w))] using rational log enclosures."""
    elo, ehi = F(367879, 10**6), F(367880, 10**6)
    assert log_bounds(elo)[1] < -1 < log_bounds(ehi)[0]
    for w, micros in ((11, 14414425), (12, 15414436)):
        lower = w+log_bounds(F(152, 5)*(1-ehi**w))[0]
        upper = w+log_bounds(F(152, 5)*(1-elo**w))[1]
        assert F(micros, 10**6) < lower <= upper < F(micros+1, 10**6)


if __name__ == "__main__":
    constants()
    rows = passive_rows()
    events, overlaps = contact_tables()
    intervals, spoiled = check_intervals()
    paths, small, rare = weighted_paths()
    print(f"{rows} passive literal flips and {events:,} selector/clock entries "
          f"({overlaps:,} overlapping raw-charge profiles).")
    print(f"{intervals:,} scheduled miniature repair traces, {spoiled:,} with no net decrease.")
    print(f"{paths:,} discounted occupation paths, {small:,} with small occupation, "
          f"including {rare:,} high contact counts.")
    print(f"{holding_time_checks()} conditional holding-time transform bounds.")
    means, changes, tight = untouched_window_checks()
    occupation_endpoints()
    print(f"{means} untouched-window means, {changes:,} one-update perturbations "
          f"({tight:,} attaining the bound), and {stopped_histories()} stopped prefixes.")
    print("Certified rolling endpoints in (14.414425, 14.414426) and (15.414436, 15.414437).")
