"""Check the two-loss calibration basin and the cold-walk coupling at its six boundary sites."""

from collections import Counter, deque
from fractions import Fraction
from itertools import product

from check_cold_calibration_transient import ORIGIN, direct, explore, loss, moves
from cold_switch_parity_walk import SignedRound, corner_witnesses
from soft_matching_expander_first_edge import TERMINALS
from two_positive_rounds_on_expander_copies import from_coordinates


def downhill_distances(states, columns, target):
    distances = {state: 0 for state in states if loss(state, 0) <= target}
    queue = deque(distances)
    while queue:
        state = queue.popleft()
        for column in columns:
            prior = state ^ column
            if prior in states and prior not in distances and loss(prior, 0) >= loss(state, 0):
                distances[prior] = distances[state] + 1
                queue.append(prior)
    assert len(distances) == len(states)
    return distances


def sublevel_controls():
    columns = moves()
    parents, _ = explore(columns, 2, 0)
    states = set(parents)
    profiles = Counter()
    literal_edges = 0
    for state in states:
        word = bytearray(from_coordinates(state ^ ORIGIN))
        energy = direct(word, 0)
        pins = tuple(1 - word[site] for site in TERMINALS)
        profiles[energy, sum(pins)] += 1
        if energy <= 1:
            assert not any(pins) and all(word[site ^ 1] for site in TERMINALS)
        for i, column in enumerate(columns):
            word[i] ^= 1
            new_energy = direct(word, 0)
            assert new_energy == loss(state ^ column, 0)
            assert ((state ^ column in states) == (new_energy <= 2))
            word[i] ^= 1
            literal_edges += 1
    assert profiles == {(0, 0): 1, (1, 0): 12, (2, 0): 336, (2, 1): 27}
    one_or_less = {state for state in states if loss(state, 0) <= 1}
    arms = {0}
    for leaf in (5, 11, 17, 23, 29, 35):
        arms.update((columns[leaf], columns[leaf] ^ columns[leaf ^ 1]))
    assert arms == one_or_less
    distances = [downhill_distances(states, columns, h) for h in (0, 1)]
    assert [max(d.values()) for d in distances] == [10, 8]
    return dict(sorted(profiles.items())), literal_edges, [dict(sorted(Counter(d.values()).items())) for d in distances]


def chances(power, odds, eta):
    w = odds * eta ** power
    return w / (1 + w)


def switch_controls():
    checks = Counter()
    _, encoder, switch, clouds, raw, _ = corner_witnesses(2)
    law = SignedRound(encoder.length, encoder.tables)
    cloud = clouds[switch]
    ids = {site: j for j, site in enumerate(cloud.sites)}
    pairs = []
    for term in TERMINALS:
        table = law.at[term][0]
        assert len(table) == 3
        pair = tuple(site for site in table if site != term)
        pairs.append(pair)
        assert all(site in ids for site in pair)
    assert len(set.union(*(set(pair) for pair in pairs))) == 6
    def set_phase(site, value):
        raw[site] = cloud.offsets[ids[site]] ^ value
    for term, pair in zip(TERMINALS, pairs):
        for a, b, mate in product((0, 1), repeat=3):
            raw[term ^ 1] = 1 - mate
            for site, phase in zip(pair, (a, b)):
                set_phase(site, phase)
            delta = law.local_costs(raw, term)
            assert delta[0] - delta[1] == 2 - a - b - 2*mate
            checks['literal terminal differences'] += 1
            for site, other in (pair, pair[::-1]):
                for pin, other_phase, opposite in product((0, 1), repeat=3):
                    set_phase(term, pin)
                    set_phase(other, other_phase)
                    set_phase(site ^ 1, opposite)
                    zero, one = law.local_costs(raw, site)
                    delta = (one - zero) * (1 - 2*cloud.offsets[ids[site]])
                    assert delta == 2 - pin - other_phase - 2*opposite
                    if pin and other_phase == opposite == 0:
                        assert delta == 1
                    checks['literal interior differences'] += 1

    # A clean test pin adds exactly the number of its occupied interior halves
    # to the excess above the empty interior, including for simultaneous pairs.
    for mask in product((0, 1), repeat=6):
        pairs_of_bits = list(zip(mask[::2], mask[1::2]))
        hostile = sum(int(len({a, b, 1}) > 1) - 1 for a, b in pairs_of_bits)
        clean = sum(int(len({a, b, 0}) > 1) for a, b in pairs_of_bits)
        assert clean - hostile == sum(mask)
        checks['simultaneous clean-pin prices'] += 1

    for eta, field in product((Fraction(1, 11), Fraction(1, 64), Fraction(1, 256)), (Fraction(3), Fraction(19))):
        for odds, m, a, b in product((1/field, Fraction(1), field), (0, 1), (0, 1), (0, 1)):
            base = chances(2 - 2*m, odds, eta)
            modified = chances(2 - 2*m - a - b, odds, eta)
            assert 0 <= modified - base <= ((a or b) * (m + field*eta) + a*b)
            checks['exact coupled terminal thresholds'] += 1
    return dict(checks)


def adaptive_scan():
    # Miniature cap with communicating plateaux. The conditional field is chosen
    # separately from the current state at every step and depends on an external record.
    levels = (0, 1, 1, 2, 2, 2, 2, 3)
    eta, field = Fraction(1, 4096), Fraction(3)
    k = 3
    counts = Counter()
    for record in ((0,)*12, (1,)*12, (0, 1)*6, (1, 1, 0)*4):
        mass = [Fraction(1)] + [Fraction(0)]*7
        for step, external in enumerate(record):
            upper_flux = [Fraction(0)]*3
            result = [Fraction(0)]*8
            for state, source in enumerate(mass):
                if not source:
                    continue
                for i in range(k):
                    dest = state ^ (1 << i)
                    odds = (field if ((state + i + step) % 3 == external) else 1/field)
                    chance = chances(levels[dest] - levels[state], odds, eta)
                    moved = source * chance / k
                    if levels[dest] <= 2:
                        result[dest] += moved
                        result[state] += source/k - moved
                    else:
                        result[state] += source/k
                    if levels[dest] > levels[state]:
                        upper_flux[levels[dest]-1] += moved
                    counts['state-specific updates'] += 1
            by_level = [sum(p for e, p in zip(levels, mass) if e == j) for j in range(3)]
            for e in range(1, 4):
                assert upper_flux[e-1] <= sum(by_level[h]*field*eta**(e-h) for h in range(e))
            assert sum(result) == 1 and result[-1] == 0
            mass = result
            counts['conditioned record steps'] += 1
    return dict(counts)


def strength_budget():
    # Since L>=2^88, 42(1+L)<=L^2, 9L<=L^2 and fixed small prefactors are <=L.
    # The loose powers leave room for the complete error and visit bounds.
    L = 2**88
    M = 2*(9*L)**960
    d1 = 10*(42*(1+L))**10*L
    d2 = 8*(42*(1+L))**8*L*(1+d1)
    g = 42*L*(d1+d2) + 3*M*(2*(L+d1)+1) + 6*d2*(L+2*M)
    assert d1 < L**22 and d2 < L**41 and M < L**1921 and g < L**1965
    assert 24*1563 == 37512
    assert 37512//2 - 1965 > 16000
    return (22, 41, 1921, 1965)


if __name__ == '__main__':
    print('Two-loss basin, literal flips and downhill distances:', sublevel_controls())
    print('Coupled physical address controls:', switch_controls())
    print('Time-dependent reflected scans:', adaptive_scan())
    print('Exponents at the allowed strengths:', strength_budget())
