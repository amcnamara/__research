"""Check the high-scope service rule on signed old clauses and both received native layouts."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource, binary_low_old_word, service_table
from check_sat_loss_at_five_row_junctions import print_native
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from setting_matched_sites_last_on_numbered_folded_sat import last_matching_assignment


def literal_loss(rows, word):
    return sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in rows)


def all_local_highs():
    counts = Counter()
    costs = 0
    for holes in combinations(range(8), 3):
        for active in range(8):
            for good in range(8):
                if good & ~active:
                    continue
                table = service_table(holes, active, good)
                typ = "fork" if table.fork else "slots"
                counts[active.bit_count(), typ] += 1
                for demand in range(8):
                    expected = any(y not in holes and demand & ~(active & ~(y ^ good)) == 0
                                   for y in range(8))
                    assert expected == (demand in table.witnesses)
                    if table.fork:
                        assert any(demand & ~mask == 0 for mask in table.maximal) == expected
                    else:
                        requested = [1 << j for j in range(3) if demand & (1 << j)]
                        represented = any(all(bit & slot for bit, slot in zip(requested, slots))
                                          for slots in permutations(table.slots, len(requested)))
                        assert represented == expected
                    costs += 1
    return dict(sorted(counts.items())), costs


def make_rows(rules, seed=None):
    rows = [literal_row(scope, hole) for scope, holes in rules for hole in holes]
    if seed is None:
        return rows
    rng = Random(seed)
    phases = {v for v in sorted({abs(v) for row in rows for v in row}) if rng.randrange(2)}
    return [tuple(-v if abs(v) in phases else v for v in row) for row in rows]


def k4_rules(*, all_forks=False):
    rules = []
    highs = defaultdict(list)
    for j, (a, b) in enumerate(combinations(range(4), 2)):
        sites = tuple(range(3*j + 1, 3*j + 4))
        rules.append((sites, (0, 4)))
        highs[a].append(sites[0])
        highs[b].append(sites[1])
    high_holes = (5, 6, 7) if all_forks else (0, 1, 7)
    rules.extend((tuple(highs[v]), high_holes) for v in range(4))
    rules.extend((tuple(3*j + 3 for j in range(i, i+3)), (1, 2, 7)) for i in (0, 3))
    return rules


def small_models():
    rng = Random(55173)
    choices = list(combinations(range(8), 3))
    comparisons = 0
    for i in range(70):
        rules = []
        for low in range(3):
            corner = rng.randrange(8)
            spare = rng.randrange(3)
            rules.append((tuple(3*low+j+1 for j in range(3)), (corner, corner ^ (1 << spare))))
        for high in range(3):
            rules.append((tuple(3*j+high+1 for j in range(3)), rng.choice(choices)))
        rows = make_rows(rules)
        model = BinaryLowSource(Counter(rows))
        fit = model.fit(trial_budget=8)
        optimum = min(literal_loss(rows, dict(enumerate(bits, 1))) for bits in product((0,1), repeat=9))
        assert fit.optimum_proved and fit.failed == literal_loss(rows, fit.word) == optimum
        comparisons += 512
    rows = make_rows(k4_rules(all_forks=True))
    model = BinaryLowSource(Counter(rows))
    relaxed = model.cost(model.match({}))
    dual = model.fit(trial_budget=1)
    assert (dual.forks, dual.three_modes, relaxed) == (4, 0, 2)
    assert dual.perfect_feasible and dual.failed == 0 and literal_loss(rows, dual.word) == 0
    return comparisons, relaxed, dual.failed


def scope_lifts():
    # Cover the whole cubic graph, including the two high scopes seeing only spare ports.
    rules = k4_rules()
    current = [(v, j, k) for j, (a, _) in enumerate(rules[:6])
               for k, (b, _) in enumerate(rules[6:]) for v in set(a) & set(b)]
    samples = []
    rng = Random(73199)
    for sheets in (1, 2, 4, 8):
        graph = nx.Graph([(('low', low), ('high', high)) for _,low,high in current])
        assert nx.is_connected(graph) and set(dict(graph.degree).values()) == {3}
        low_sites = defaultdict(list)
        high_sites = defaultdict(list)
        for name, low, high in current:
            low_sites[low].append(name)
            high_sites[high].append(name)
        lifted = []
        for low, sites in sorted(low_sites.items()):
            base = rules[low // sheets]
            sites.sort(key=lambda v: (v-1)//sheets)
            lifted.append((tuple(sites), base[1]))
        for high, sites in sorted(high_sites.items()):
            base = rules[6+high // sheets]
            sites.sort(key=lambda v: (v-1)//sheets)
            lifted.append((tuple(sites), base[1]))
        rows = make_rows(lifted, seed=2 if sheets == 1 else 109+sheets)
        found = BinaryLowSource(Counter(rows)).fit()
        earlier = last_matching_assignment(Counter(rows))
        assert found.forks == 0 and literal_loss(rows, found.word) == 0
        assert len(earlier.unmatched_lows) == 2*sheets
        # The eligible matching depends on unsigned scopes and spare positions.
        # Pick the two other singleton holes at each matched high. This forces
        # both unmatched port values to zero in every safe completion for that M.
        fixed = set(earlier.matched_sites.values())
        adversarial = []
        for scope, holes in lifted:
            if len(holes) == 3 and fixed.intersection(scope):
                holes = (7, *(1 << j for j, v in enumerate(scope) if v not in fixed))
                assert len(holes) == 3
            adversarial.append((scope, holes))
        bad_rows = make_rows(adversarial)
        pinned = last_matching_assignment(Counter(bad_rows))
        assert pinned.matched_sites == earlier.matched_sites
        assert pinned.failed_clauses == literal_loss(bad_rows, pinned.word) == 2*sheets
        assert literal_loss(bad_rows, binary_low_old_word(bad_rows)) == 0
        samples.append((sheets, len(rows), len(earlier.unmatched_lows),
                        literal_loss(rows, earlier.word), found.failed, pinned.failed_clauses))
        current = [(2*(v-1)+s+1, 2*low+s, 2*high+(s ^ phase))
                   for v, low, high in current for phase in [rng.randrange(2)] for s in (0, 1)]
    assert samples[0][-3:] == (1, 0, 2)
    return samples


def native_pair():
    rows = make_rows(k4_rules(), seed=2)
    native, truth_checks, nindices = triangle_inventory(rows, 13747)
    assert literal_loss(rows, binary_low_old_word(rows)) == 0
    assert last_matching_assignment(Counter(rows)).failed_clauses == 1
    copies = 32
    lift = SocketLift(native, copies, 64, Random(6739), by_sign=True)
    original = ordinary_rows(tuple(lift.materialize()))
    rng = Random(413223)
    switches = {v for v in sorted({abs(i) for row in original for i in row}) if rng.randrange(2)}
    raw = [tuple(-v if abs(v) in switches else v for v in row) for row in original]
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [tuple(reversed(row)) for group in blocks for row in group]
        del blocks
        rng.shuffle(printed)
        fit = numbered_triangle_services(printed)
        assert fit is not None and len(fit.clauses) == len(rows)
        prior = last_matching_assignment(fit.clauses)
        assert len(prior.unmatched_lows) == 2
        actual = tuple(literal_loss(printed, word) for word in fit.words)
        assert actual == fit.costs == (0, 0) and fit.old_loss == fit.shared_cost == 0 and fit.length == 2
        assert len(set().union(*(set(map(abs, row)) for row in fit.clauses))) == 18
        nbits = len({abs(v) for row in printed for v in row})
        assert all(len(word) == nbits for word in fit.words)
        true = numbered_triangle_services(printed, lengths=[copies])
        assert true is not None and true.length == copies and true.shared_cost == true.old_loss == 0
        assert true.costs == tuple(literal_loss(printed, w) for w in true.words) == (0, 0)
        previous = numbered_triangle_services(printed, lambda clauses: last_matching_assignment(clauses).word,
                                              lengths=[copies])
        assert previous.shared_cost == 2*copies*previous.old_loss
        assert previous.costs == tuple(literal_loss(printed, w) for w in previous.words)
        assert (previous.old_loss, previous.shared_cost, previous.costs) == (1, 64, (32, 32))
        reports.append((len(printed), len(fit.words[0]), fit.length,
                        len(prior.unmatched_lows), prior.failed_clauses, actual,
                        (true.length, true.costs), (previous.old_loss, previous.shared_cost, previous.costs)))
        del printed, fit, true, previous
    return len(native), len(lift.labels), sum(map(len, lift.clouds.values())), len(switches), truth_checks, nindices, reports


def growing_comparison():
    from sympy import Matrix
    rules = k4_rules()
    incidence = Matrix([[len(set(low) & set(high)) for high, _ in rules[6:]]
                        for low, _ in rules[:6]])
    assert (incidence.T * incidence).eigenvals() == {9: 1, 5: 1, 2: 2, 0: 2}
    p = Fraction(1, 4)
    mu = sum(sum(comb(15, j)*p**j*(1-p)**(15-j) for j in range(i, 16))**2 for i in range(1, 16))
    e = Fraction(1, 2**40)
    variation = 3*e + 5*e/(1-e)
    bound = (1-e)*(mu - Fraction(15, 2)*(Fraction(1, 2**25) + Fraction(73, 75)**275) - 915*variation)
    assert bound > Fraction(281268, 100000) > Fraction(45, 16)
    return float(bound)


if __name__ == "__main__":
    print("All literal high service and slot tests", all_local_highs())
    print("Exhaustive signed words and the two-mode control", small_models())
    print("Cubic covers (sheets, clauses, matching deficit, old and new losses)", scope_lifts())
    print("Base spectral certificate and fixed-matching loss/P from 550 outer copies", growing_comparison())
    print("Genuine folded masks and blind complete native words", native_pair())
