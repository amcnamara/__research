"""Audit cyclic marks by permuting whole copies in the exact signed socket measure."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, REPAIR, log_bounds
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, optimal_word
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, row_marks
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift, ball
from scoring_pivot_words_from_comparison_histograms import BANKS
from signed_cut_or_clique_forest_on_ordinary_triples import lift_named_word


def fixed_count_orbits():
    # Type 1 has two positive and one negative base occurrence. Type 2 has
    # one of each. Type 1 has positive quotas (2,1,1) and negative (0,1,1).
    base = ((1, 3, -4, 2, 5, 6, 7, -8), (1, 9, 10, -2, 11, 12, -13, 14),
            (-1, 15, 16, 17, -18, 19, 20, 21))
    copies = 2
    prototype = SocketLift(base, copies, 2, by_sign=True, rng=Random(741))
    groups = (1, -1, 2, -2)
    labels = {}
    for signed, ports in prototype.groups.items():
        start = prototype.clouds[abs(signed)].start
        labels[signed] = tuple(prototype.labels[i][slot] - start for i, slot in ports)
    sizes = tuple(len(labels[g]) for g in groups)
    assert sizes == (4, 2, 2, 2)
    quotas = tuple(tuple(sorted(Counter(labels[g]).items())) for g in groups)
    assert quotas == (((0, 2), (1, 1), (2, 1)), ((1, 1), (2, 1)),
                      ((0, 1), (1, 1)), ((0, 1), (1, 1)))
    # Independent Bernoulli bits conditioned on their true counts have precisely
    # the orbit multiplicities obtained by projecting the actual labelled pools.
    records = orbit_count = mode_checks = 0
    for clone_bits in product((0, 1), repeat=5):
        bits = {1: clone_bits[:3], 2: clone_bits[3:]}
        options = []
        for g in groups:
            law = Counter(tuple(bits[abs(g)][v] for v in seq)
                          for seq in set(permutations(labels[g])))
            assert len(set(law.values())) == 1
            weight = sum(next(iter(law)))
            assert len(law) == len(tuple(combinations(range(len(labels[g])), weight)))
            options.append(tuple(law))
            mode_checks += 1
        signatures = defaultdict(Counter)
        for placement in product(*options):
            rows = [[int(lit < 0) for lit in star] for star in base for _ in range(copies)]
            for g, values in zip(groups, placement):
                for (i, slot), value in zip(prototype.groups[g], values):
                    rows[i][slot] ^= value
            tables = []
            for truths in rows:
                # Signed pivot requests for the two positive, then the two negative rows.
                requests = [int(truths[2*j] == truths[2*j+1]) ^ (j >= 2) for j in range(4)]
                tables.append(sum((requests[a] ^ requests[2+b]) << (2*a+b)
                                  for a, b in product(range(2), repeat=2)))
            orbit = tuple(tuple(sorted(tables[i:i+copies])) for i in range(0, len(tables), copies))
            marked = sum((table >> (i % 4)) & 1 for i, table in enumerate(tables))
            signatures[orbit][marked] += 1
            records += 1
        for orbit, observed in signatures.items():
            counts = Counter({0: 1})
            for b, tables in enumerate(orbit):
                schedule = tuple((b*copies+i) % 4 for i in range(copies))
                local = Counter(sum((table >> tag) & 1 for table, tag in zip(tables, tags))
                                for tags in permutations(schedule))
                counts = Counter({n: sum(counts[x]*local[n-x] for x in counts)
                                  for n in range(max(counts)+max(local)+1)})
            for n in counts.keys() | observed.keys():
                assert counts[n]*observed.total() == observed[n]*counts.total()
            orbit_count += 1
    return sizes, records, orbit_count, mode_checks


def signed_twins(star, copies):
    base = (tuple(star), tuple(-v for v in star))
    placement = {v: tuple(range(copies)) for s in base for v in s}
    return SocketLift(base, copies, 2, by_sign=True, placements=placement)


def true_scores(rows, word):
    checks = MarkedComparisons(rows, row_marks(rows, compiled=True))
    packed = sum(word[v] << j for j, v in enumerate(checks.sampler.names))
    return F(sum(checks.profile(word).values()), len(checks.probes)), checks.sampler.score(packed).pair_error


def prefix_reversal():
    # At the zero word the left requests are zero, and right requests 0,6,7 are one.
    star = list(range(1, 61))
    for j in (*range(15), 15, 21, 22):
        star[2*j+1] *= -1
    lift = signed_twins(star, 3)
    word = {v: int(v == lift.clouds[1].start) for cloud in lift.clouds.values() for v in cloud}

    def discrepancy(hits):
        full = sum(F(3, 15) + bit*F(9, 225) for bit in hits)/6
        marked = F(sum(bit ^ (j == 0) for j, bit in enumerate(hits)), 6)
        return marked-full

    exact = []
    conditioned = []
    for first, second in product(range(3), repeat=2):
        hits = tuple(int(j == (first if b == 0 else second)) for b in range(2) for j in range(3))
        for sign, location in ((1, first), (-1, second)):
            order = [0, 1, 2]
            order[0], order[location] = order[location], order[0]
            for (i, slot), offset in zip(lift.groups[sign], order):
                lift.labels[i][slot] = lift.clouds[1][offset]
        rows = ordinary_rows(tuple(lift.materialize()))
        mark, population = true_scores(rows, word)
        assert mark-population == discrepancy(hits)
        exact.append(mark-population)
        if hits[0]:
            conditioned.append(mark-population)
    iid = after_iid = F(0)
    for hits in product((0, 1), repeat=6):
        probability = F(2**(6-sum(hits)), 3**6)
        iid += probability*discrepancy(hits)
        if hits[0]:
            after_iid += 3*probability*discrepancy(hits)
    assert sum(exact)/9 == iid == F(79, 450)
    assert after_iid == F(3, 50) and sum(conditioned)/3 == -F(7, 150)
    return len(exact), iid, after_iid, sum(conditioned)/3


def marked_switch():
    # Independent row allocations at the two original stars, all signed capacities fixed.
    lift = signed_twins(range(1, 61), 3)
    word = dict.fromkeys((v for cloud in lift.clouds.values() for v in cloud), 0)
    for i in (0, 1):
        for j in range(30):
            desired = i if j < 15 else int((j-15 == i) == bool(i))
            a, b = lift.labels[i][2*j:2*j+2]
            word[a] = i if j == 0 else 0
            word[b] = word[a] ^ 1 ^ (j >= 15) ^ desired
    before = true_scores(ordinary_rows(tuple(lift.materialize())), word)
    lift.swap((0, 0), (1, 0))
    after = true_scores(ordinary_rows(tuple(lift.materialize())), word)
    change = 6*((after[0]-after[1]) - (before[0]-before[1]))
    assert change == F(476, 225)
    cases = 0
    for opposite_ones in range(16):
        for selected_one in (0, 1):
            if not 0 <= opposite_ones-selected_one <= 14:
                continue
            for affected_mark in (False, True):
                delta = int(affected_mark)*(1-2*selected_one) - F(15-2*opposite_ones, 225)
                assert abs(delta) <= F(238, 225)
                cases += 1
    return cases, change


def spaced_extremal_repair():
    # With degree two each clone joins a positive and a negative star.
    # The cyclic shifts are distinct. Exchange two positive sockets of type
    # one to plant a single double edge in this projected bipartite graph.
    copies = 512
    star = tuple(range(1, 61))
    placements = {}
    for offset, site in enumerate(star):
        placements[site] = list(range(copies))
        placements[-site] = [(i-offset) % copies for i in range(copies)]
    placements[1][0], placements[1][1] = placements[1][1], placements[1][0]
    lift = SocketLift((star, tuple(-v for v in star)), copies, 2,
                      by_sign=True, placements=placements)

    def double_edges():
        pairs = Counter()
        for cloud in lift.clouds.values():
            for clone in cloud:
                endpoints = tuple(sorted(~v for v in lift.graph[clone]))
                assert len(endpoints) == 2
                pairs[endpoints] += 1
        return [(pair, n) for pair, n in pairs.items() if n > 1]

    def scaled_discrepancy():
        total = 0
        for i, (_, signed) in enumerate(lift.materialize()):
            vals = [word[abs(v)] ^ (v < 0) for v in signed]
            req = [int(vals[2*j] == vals[2*j+1]) ^ (j >= 15) for j in range(30)]
            a, b = divmod(i % 225, 15)
            pos, neg = sum(req[:15]), sum(req[15:])
            total += 225*(req[a] ^ req[15+b]) - pos*(15-neg) - (15-pos)*neg
        return total

    assert double_edges() == [((0, copies+1), 2)]
    cycle = {~0, ~(copies+1), lift.labels[0][0], lift.labels[0][1]}
    partner = (225, 0)
    assert set(lift.edge(partner)).isdisjoint(ball(lift.graph, cycle, 4))
    word = dict.fromkeys((v for cloud in lift.clouds.values() for v in cloud), 0)
    for side, i in enumerate((0, 225)):
        for j in range(30):
            desired = side if j < 15 else int((j == 15) == bool(side))
            a, b = lift.labels[i][2*j:2*j+2]
            word[a] = side if j == 0 else 0
            word[b] = word[a] ^ 1 ^ (j >= 15) ^ desired
    before = scaled_discrepancy()
    lift.swap((0, 0), partner)
    assert not double_edges()
    assert scaled_discrepancy()-before == 476
    return len(lift.labels), sum(map(len, lift.clouds.values())), F(476, 225)


def classifier_rates():
    copies = 2**16 * DEGREE
    assert 2**37 < copies+1 < 2**38 and 38*F(694, 1000) < 27
    assert log_bounds(F(2))[1] < F(694, 1000)
    price = F(60, DEGREE)*F(694, 1000) + F(224*27, copies)
    t = F(249, 100000)
    assert t+8*REPAIR < F(1, 400)
    assert 2*t*t-price > F(7, 10**7)
    assert F(137, 440)-F(1, 400) == F(1359, 4400)
    z = F(71, 72)
    ref = 1-(1-z)*F(137, 225)
    equality = []
    for c, (a, _) in BANKS.items():
        factor = 1-(1-z)*F(c, 225)
        assert factor**11 <= ref**a
        if factor**11 == ref**a:
            equality.append(c)
    assert sorted(equality) == [0, 137]
    h = F(30967, 100000)
    # Cover even the older variant with two repair budgets of tau*P each.
    pre_price = F(45, 8) - 60*REPAIR
    exponent = (h+4*REPAIR)*log_bounds(z)[0] - pre_price/11*log_bounds(ref)[1] - price
    assert exponent > F(7, 10**8)
    return len(BANKS), float(2*t*t-price), float(exponent)


def balanced_hostile_schedule():
    copies = 225
    lift = signed_twins(range(1, 61), copies)
    rows = ordinary_rows(tuple(lift.materialize()))
    guide = {}
    for i in range(copies):
        address = divmod(i, 15)
        for bank in (0, 1):
            for j in range(15):
                offset = (j-address[bank]) % 15
                # The marked left pair is equal, the marked right pair is mixed.
                rank = (offset-bank) % 15
                pair = (0, 0) if rank < 5 else (1, 1) if rank < 11 else (0, 1)
                sites = lift.labels[i][30*bank+2*j:30*bank+2*j+2]
                guide.update(zip(sites, pair))
    mark, population = true_scores(rows, guide)
    assert (mark, population) == (0, F(137, 225))
    source = optimal_word(rows, guide)
    score = literal_score(rows, source)
    assert score == 2475 == literal_score(rows, optimal_word(rows, {v: 1-b for v, b in guide.items()}))
    assert 32*score > 3*len(rows)
    # Arbitrary reordering of the copies still permits a balanced zero schedule
    # chosen after seeing the literal masks. Each original comparison gives a
    # distinct feasible right vertex in the corresponding perfect matching.
    rng = Random(1409)
    for first in (0, copies):
        permutation = list(range(copies))
        rng.shuffle(permutation)
        chosen = []
        for i in permutation:
            a, b = divmod(i, 15)
            left = rows[30*(first+i)+a]
            right = rows[30*(first+i)+15+b]
            requests = [int(cl[0] < 0) ^ int((guide[abs(cl[1])] ^ (cl[1] < 0))
                                             == (guide[abs(cl[2])] ^ (cl[2] < 0)))
                        for cl in (left, right)]
            assert requests[0] == requests[1]
            chosen.append(15*a+b)
        assert sorted(chosen) == list(range(225))
    native = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        flat = [cl for block in blocks for cl in block]
        full = lift_named_word(rows, source, decorated)
        assert literal_score(flat, full) == score
        native.append(len(flat))
    return len(rows), score, native


if __name__ == "__main__":
    print("Signed pool sizes, exact placements, copy orbits and projected quotas", fixed_count_orbits())
    print("Full-width matched classes and three signed biases", prefix_reversal())
    print("Single-site bounds and attained two-star switch", marked_switch())
    print("Spaced cycle repair, inspected clones and attained cost", spaced_extremal_repair())
    print("Histogram prices and certified exponents after all clone words", classifier_rates())
    print("Hostile balanced marks, native loss and full row counts", balanced_hostile_schedule())
