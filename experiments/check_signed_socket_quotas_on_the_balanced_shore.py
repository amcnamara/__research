"""Exhaust the rounded sign profiles, test exchanges, and score actual balanced prints."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from balanced_pivot_degree_reduction import common_price
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_tables_for_balanced_pivot_sources import (
    optimal_word, ordinary_rows, product_price, star_loss,
)
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift, ball, parameters


def quota_bound():
    words = saturated = 0
    for degree in (2, 4, 8):
        for size in range(1, 10):
            for plus in range(degree*size + 1):
                low, extra = divmod(plus, size)
                quota = [low + (i < extra) for i in range(size)]
                assert sum(quota) == plus and max(quota) - min(quota) <= 1
                for mask in range(1 << size):
                    ones = mask.bit_count()
                    positive_ones = sum(q for i, q in enumerate(quota) if mask >> i & 1)
                    negative_ones = degree * ones - positive_ones
                    numerator = (abs(size * positive_ones - plus * ones)
                                 + abs(size * negative_ones - (degree*size-plus) * ones))
                    assert 2 * numerator <= size**2
                    words += 1
                    saturated += 2 * numerator == size**2
    assert saturated
    return words, saturated


def sign_counts(lift):
    profiles = {}
    for group, ports in lift.groups.items():
        profiles[group] = Counter(lift.labels[i][j] for i, j in ports)
    for site, cloud in lift.clouds.items():
        plus, minus = profiles.get(site, Counter()), profiles.get(-site, Counter())
        actual = [plus[v] for v in cloud]
        assert max(actual) - min(actual) <= 1
        assert all(plus[v] + minus[v] == lift.degree for v in cloud)
    return profiles


def exact_signed_laws():
    base = [(1, 2, 3, 4), (1, -2, 5, 6), (-1, 2, 7, 8)]
    plus = sorted(set(permutations((0, 0, 1, 2))))
    choices = list(product(plus, [(1, 2), (2, 1)]))
    words = [{i: int(i <= 6 and (mask >> (i-1)) & 1) for i in range(1, 13)}
             for mask in range(64)]
    sums = [0] * len(words)
    samples = largest = saturation = 0
    scores = {}
    for (p1, n1), (p2, n2) in product(choices, repeat=2):
        layout = {v: (0, 0) for v in range(3, 9)}
        layout.update({1: p1, -1: n1, 2: p2, -2: n2})
        lift = SocketLift(base, 2, 2, placements=layout, by_sign=True)
        signed = sign_counts(lift)
        before = tuple(star for _, star in lift.materialize())
        for star in before:
            if star not in scores:
                scores[star] = [star_loss(star, word) for word in words]
        for i in range(len(words)):
            sums[i] += sum(scores[star][i] for star in before)
        first = lift.groups[1][0]
        other = next(port for port in lift.groups[1] if lift.edge(port)[1] != lift.edge(first)[1])
        lift.swap(first, other)
        assert sign_counts(lift) == signed
        after = tuple(star for _, star in lift.materialize())
        for star in after:
            if star not in scores:
                scores[star] = [star_loss(star, word) for word in words]
        for i in range(len(words)):
            change = abs(sum(scores[after[j]][i] - scores[before[j]][i]
                             for j in (first[0], other[0])))
            largest = max(largest, change)
            saturation += change == 1
            samples += 1
    assert largest == 1
    for i, word in enumerate(words):
        means = {v: F(sum(word[k]*n for k, n in counts.items()), counts.total())
                 for v, counts in signed.items()}
        expected = sum(product_price(star, {abs(v): means[v] for v in star}) for star in base)
        assert 2 * len(choices)**2 * expected == sums[i]
        _, _, common = lift.decode_exterior(word)
        # Only the first two types have a sign split. Each has three clones and L=2.
        assert abs(2*expected - 2*common) <= 3
    return len(choices)**2, samples, saturation, len(words)


def connected_graph_controls():
    # Type 1 has positive-only clones and mixed clones. Every negative socket
    # belongs to a mixed clone, so common signed occurrences can link its components.
    base = [(1, 2, 3, 4), (1, 5, 6, 7), (1, 8, 9, 10), (-1, 11, 12, 13)]
    copies = 8
    layout = {v: tuple(i//2 for i in range(copies)) for v in range(2, 14)}
    layout[1] = tuple(i//2 for i in range(16)) + tuple(range(8, 16))
    layout[-1] = tuple(range(8, 16))
    lift = SocketLift(base, copies, 2, placements=layout, by_sign=True)
    initial = sign_counts(lift)
    assert len(ball(lift.graph, [-1], len(lift.graph))) < len(lift.graph)
    joins = lift.join_components()
    assert joins and initial == sign_counts(lift)
    assert len(ball(lift.graph, [-1], len(lift.graph))) == len(lift.graph)
    switches = 0
    for seed in range(3):
        random_lift = SocketLift(base, 128, 4, rng=Random(seed), by_sign=True)
        initial = sign_counts(random_lift)
        steps = random_lift.remove_short_cycles(4, 400)
        assert steps
        random_lift.join_components()
        assert initial == sign_counts(random_lift)
        assert not any(random_lift.on_short_cycle(port, 4)
                       for ports in random_lift.groups.values() for port in ports)
        switches += len(steps)
    return len(joins), switches


def physical(rng):
    base = []
    for _ in range(3):
        names = rng.sample(range(1, 61), 60)
        star = []
        for j in range(30):
            a, b = names[2*j:2*j+2]
            bit = rng.randrange(2)
            star.extend((-a if bit else a, -b if (bit ^ (j < 15) ^ (j == 16)) else b))
        base.append(star)
    lift = SocketLift(base, 8, 2, rng=rng, by_sign=True)
    before = sign_counts(lift)
    lift.join_components()
    assert sign_counts(lift) == before
    rows = ordinary_rows(tuple(lift.materialize()))
    totals = []
    tested = 0
    for planted in (True, False):
        ext = {v: 0 if planted else rng.randrange(2) for v in lift.graph if v > 0}
        word = optimal_word(rows, ext)
        if planted:
            word.update({abs(p): 0 for p, _, _ in rows})
        loss = literal_score(rows, word)
        if planted:
            assert loss == 0
            exceptions = [row for row in rows if sum(word[abs(v)] ^ (v < 0) for v in row) % 2 == 0]
            assert len(exceptions) == len(lift.labels) and all(row[0] < 0 for row in exceptions)
        totals.append(loss)
        for decorated in (False, True):
            printed = [r for block in print_native(rows, decorated)[2] for r in block]
            shuffled, names = transformed(printed, rng)
            full = lift_named_word(rows, word, decorated)
            switched = {abs(v): full[u] ^ (v < 0) for u, v in names.items()}
            assert literal_score(shuffled, switched) == loss
            tested += len(printed)
    assert totals[1]
    return len(rows), tuple(totals), tested


def constants():
    degree = 29_236_594
    eta = F(1, 2**50)
    a = F(153974692877, 10**15)
    # The artanh series gives both sides without floating logarithms.
    terms = 16
    lower = sum(F(2, (2*j+1)*3**(2*j+1)) for j in range(terms))
    upper = lower + F(9, 4*(2*terms+1)*3**(2*terms+1))
    rational_upper = F(69314718056, 10**11)
    assert lower < upper < rational_upper
    delta = common_price(15, F(1, 4)) - F(3, 32)
    assert (degree-2) * (delta - F(1, degree-2))**2 < lower
    assert degree * a*a > rational_upper and degree * (delta - F(1, degree))**2 > upper
    rate = 60*a*a - 60*rational_upper/degree
    margin = delta - F(1, degree) - a - 77*eta - eta/15
    assert margin > F(1498, 10**15)
    endpoint = F(1, 4) - F(1, 2**39)
    assert common_price(15, endpoint) > F(3, 32) + F(1, degree) + a + eta/15 + 10*eta
    assert endpoint/2 + 32*eta < F(1, 8) - 4*eta
    for count in (1, 73, 2**400):
        copies, g, budget = parameters(count, degree, a, eta, rational_upper, by_sign=True)
        assert 4 <= g and (59*(degree-1))**(g//4) * eta >= 1
        assert 16 * degree**(g+3) < copies and 64 * count * degree**(g+1) <= budget
        assert count * copies * rate >= 4
    return degree, float(margin), float(rate), float(common_price(15, endpoint))


if __name__ == "__main__":
    print("Quota words and exact bias saturations", quota_bound())
    print("Signed layouts, sign exchanges, saturated exchanges and product prices", exact_signed_laws())
    print("Signed-group joins and short-cycle repairs", connected_graph_controls())
    print("True ternary rows, optimized losses and microscopic scores", physical(Random(296593)))
    print("First even envelope degree, strict margin, tail rate and reverse price", constants())
