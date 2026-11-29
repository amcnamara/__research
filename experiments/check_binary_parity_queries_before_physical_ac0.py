"""Finite cleanup, polynomial-evaluation menu, and the registered microscopic YES/far pair."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from binary_parity_queries_before_physical_ac0 import TwoParityMenu, binary_span, greedy_pairs, pin_short_dependencies
from check_physical_energy_on_projected_xor_charges import gap_fixture
from physical_energy_on_projected_xor_charges import ChargeProjection, charge_checks


def verify_marginals(vectors, pins):
    words = [w for w in range(1 << 12) if not w & pins and all((w & v).bit_count() % 2 == 0 for v in vectors)]
    free = [i for i in range(12) if not pins >> i & 1]
    checked = 0
    for i, j in combinations(free, 2):
        count = Counter(((w>>i)&1, (w>>j)&1) for w in words)
        assert len(count) == 4 and len(set(count.values())) == 1
        checked += 4
    return checked


def cleanup_controls():
    dual = (0b111100001111, 0b000011111111)
    assert min(w.bit_count() for w in binary_span(dual) if w) == 8
    events = Counter()
    marginals = 0
    for a, b in combinations(range(1, 128), 2):
        # Include dense versions of short masks that coincide only on the true code.
        probes = (a ^ (dual[0] if a % 2 else 0), b ^ (dual[1] if b % 2 else 0))
        pins, added = pin_short_dependencies(dual, probes, 2)
        assert pins.bit_count() <= 2*len(added) <= 4
        assert all(not w & ~pins or (w & ~pins).bit_count() > 2 for w in binary_span((*dual, *probes)))
        events[len(added)] += 1
        if (a+131*b) % 311 == 0:
            marginals += verify_marginals(probes, pins) + verify_marginals((*dual, *probes), pins)
    assert events == {0:2835, 1:2520, 2:2646}
    # Equality at (q+1)k=distance permits two short dependencies from one query.
    pins, added = pin_short_dependencies((63,), (7,), 3)
    assert pins == 63 and len(added) == 2
    return events, marginals


def inner_controls():
    assert Fraction(4, 3)**768 > 2**10 * Fraction(13, 12)**2560
    records = []
    for t in (3, 5, 6):
        pairs = greedy_pairs(t, 256*(t+1))
        costs = [sum(not ((a & word).bit_count() % 2 or (b & word).bit_count() % 2) for a, b in pairs)
                 for word in range(1, 1 << t)]
        assert 10*max(costs) < 3*len(pairs)
        records.append((t, len(pairs), max(costs)))
    return records


def small_menus():
    records = []
    for bits in (1, 3, 6, 9):
        menu = TwoParityMenu(1 << i for i in range(bits))
        assert menu.seeds.bit_count() == 1
        precomputed = [menu.masks(seed) for seed in range(menu.seeds)]
        assert all(pair == (0, 0) or (pair[0] | pair[1]).bit_length() <= bits for pair in precomputed)
        worst = 0
        for syndrome in range(1 << bits):
            false_yes = 0
            for point in range(menu.size):
                symbol = menu.symbol(syndrome, point)
                for j, (a, b) in enumerate(menu.inner):
                    first, second = precomputed[point*len(menu.inner)+j]
                    assert (a & symbol).bit_count() % 2 == (first & syndrome).bit_count() % 2
                    assert (b & symbol).bit_count() % 2 == (second & syndrome).bit_count() % 2
                    false_yes += not ((a & symbol).bit_count() % 2 or (b & symbol).bit_count() % 2)
            if syndrome:
                assert 3*false_yes < menu.seeds
                worst = max(worst, false_yes)
            else:
                assert false_yes == menu.seeds
        records.append((bits, menu.seeds, worst))
    return records


def physical_pair():
    header, body, far, _ = gap_fixture()
    checks = charge_checks(header, body)
    menu = TwoParityMenu(checks)
    syndrome = sum(((h & far).bit_count() % 2) << j for j, h in enumerate(checks))
    assert syndrome
    # On this dimension the full field is shorter than the generic inner budget.
    assert len(menu.inner) == menu.size
    zeros = sum(menu.symbol(syndrome, point) == 0 for point in range(menu.size))
    false_yes = zeros * menu.size + (menu.size-zeros) * (menu.size//4)
    assert 3 * false_yes < menu.seeds
    rng = Random(65791)
    comparisons = 0
    for decorated in (False, True):
        projection = ChargeProjection(header, body, decorated)
        for seed in [0, menu.seeds-1, *(rng.randrange(menu.seeds) for _ in range(72))]:
            masks = menu.masks(seed)
            for query, mask in zip(menu.physical_queries(projection, seed), masks, strict=True):
                offset, rows = query
                for word in (0, far):
                    value = offset
                    for row in rows:
                        value ^= projection.row(lambda e: (word >> e) & 1, row)[2] < 0
                        comparisons += 1
                    assert value == (word & mask).bit_count() % 2
    return menu.dimension, menu.seeds, false_yes, zeros, comparisons


if __name__ == '__main__':
    print('Query-pair cleanup depths and exact residual marginal entries:', cleanup_controls(), flush=True)
    print('Greedy inner tables and worst number of zero pairs:', inner_controls(), flush=True)
    print('Complete small syndrome menus:', small_menus(), flush=True)
    print('Actual gap-pair syndrome dimension, seed count, false YES count, roots, and literal sign reads:',
          physical_pair(), flush=True)
