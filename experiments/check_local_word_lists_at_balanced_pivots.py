"""Check filtered stars, short pivot projections, component menus and both native prints."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from balanced_pivot_degree_reduction import common_price, compiled_sections
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from reconciling_local_words_at_balanced_pivots import (
    BinaryMenus, best_cut_pairs, distinct_component_slots, minimal_entries, native_cut_pair_word)
from small_components_of_the_balanced_exterior import ExteriorComponents, exact_replication_scale


def outer_filter():
    # A distinguished site has five occurrences. Copy labels distinguish the
    # positions of repeated questions, even if four occurrences use one scope.
    laws = [(4, 1), (3, 2), (2, 2, 1), (1, 1, 1, 1, 1)]
    outer_tests = 0
    for length in range(1, 6):
        for factors in product(laws, repeat=length):
            largest = 1
            for multiplicities in factors:
                assert sum(multiplicities) == 5
                largest *= max(multiplicities)
            assert F(largest, 5**length) <= F(4, 5)**length
            outer_tests += 1
    base = [(1,2,3)]*4 + [(4,5,6)]*4 + [(1,2,4),(3,5,6)]
    assert set(Counter(v for row in base for v in row).values()) == {5}
    for u in range(1, 5):
        choices = [[row for row in base if site in row] for site in range(1, u+1)]
        masses = Counter(tuple((copy, scope) for copy, scope in enumerate(selected))
                         for selected in product(*choices))
        assert masses.total() == 5**u and max(masses.values()) == 4**u
    # Exact trim conditioning, with different W distributions on the two signs.
    checks = 0
    for plus, minus in product(product(range(5), repeat=2), repeat=2):
        if not 0 < sum(plus) == sum(minus) <= 5:
            continue
        for bounds in ((4, 1), (3, 2)):
            if any(x > limit for bank in (plus, minus) for x, limit in zip(bank, bounds)):
                continue
            k = sum(plus)
            for a, b in product((plus, minus), repeat=2):
                conditional = F(sum(x*y for x, y in zip(a, b)), k*k)
                assert F(k, 5)*conditional <= F(max(bounds), 5)
                checks += 1
    groups = {90: ([(1, 2), (-1, -2), (3, 4), (-3, -4)],
                   [(1, -2), (-1, 2), (3, -4), (-3, 4)])}
    before = kept = 0
    signed = Counter()
    for _, _, rows in compiled_sections(groups, 1, 4, exact_replication_scale([4], 1)):
        before += 1
        if (abs(rows[0][1])-1)//8 == (abs(rows[1][1])-1)//8:
            continue
        kept += 1
        for i, (_, a, b) in enumerate(rows):
            signed[i, a, b] += 1
    assert 2*kept == before
    assert all(signed[i, -a, -b] == mass for (i, a, b), mass in signed.items())
    assert F(comb(30, 2))*F(4, 5)**109/(1-F(1, 2**25)) < F(1, 2**25)
    return outer_tests, checks, kept, before


def signed_path(h, root, fresh, positive):
    # A chain from one literal to its negation forbids the initial literal being true.
    start = root if positive else -root
    path = [start] + list(range(fresh, fresh+h-1)) + [-start]
    return [(-a, b) for a, b in zip(path, path[1:])]


def forbidden_corner(h):
    pivots = list(range(1, 2*h+1))
    root = 2*h+1
    pairs = signed_path(h, root, root+1, True) + signed_path(h, root, root+h, False)
    main = [(p, a, b) for p, (a, b) in zip(pivots, pairs)]
    return pad(main.copy(), pivots, root+2*h), main


def local_projections():
    from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
    graph_tests = masks = native_rows = 0
    for n in (3, 4):
        all_edges = tuple(combinations(range(1, n+1), 2))
        for edge_count in range(1, len(all_edges)+1):
            for edges in combinations(all_edges, edge_count):
                graph = nx.Graph(edges)
                girth = nx.girth(graph)
                failures = 0
                for signs in product(range(4), repeat=edge_count):
                    equations = [(a if not s&1 else -a, b if not s&2 else -b)
                                 for (a, b), s in zip(edges, signs)]
                    feasible = named_two_sat(range(1, n+1), equations)
                    failures += feasible is None
                    graph_tests += 1
                if edge_count < 2*girth:
                    assert failures == 0
                if edge_count == 6:
                    assert failures == 48
    for h in range(3, 8):
        rows, main = forbidden_corner(h)
        model = ExteriorComponents(rows)
        assert distinct_component_slots(model)
        assert nx.girth(nx.Graph((abs(a), abs(b)) for _, a, b in main)) == h
        sites = {abs(v) for _, a, b in main for v in (a, b)}
        for mask in range(1 << (2*h)):
            active = [(a, b) for i, (_, a, b) in enumerate(main) if mask >> i & 1]
            assert (named_two_sat(sites, active) is None) == (len(active) == len(main))
            masks += 1
        if h == 4:
            from small_components_of_the_balanced_exterior import native_word
            rng = Random(443)
            for mode in (False, True):
                raw = [row for packet in print_native(rows, mode)[2] for row in packet]
                received, names = transformed(raw, rng)
                for turned in (0, 1, 4, 8):
                    fixed = {abs(names[p]): int(p == turned) ^ (names[p] < 0) for p, _, _ in main}
                    cost, word, _ = native_word(received, 2*h, pivots=fixed)
                    assert literal_score(received, word) == cost == int(turned == 0)
                    native_rows += len(received)
    return graph_tests, masks, native_rows


def grid_host(side, types):
    rows = []
    for i, j in product(range(side), repeat=2):
        for t in range(types):
            pivot = 1+(i*side+j)*types+t
            for slot in range(30):
                # Every local cell stays connected. Two switched slots supply torus grid edges.
                u = (i+int(t == 0 and slot == 0)) % side
                v = (j+int(t == 0 and slot == 1)) % side
                group = (u*side+v)*30+slot
                a = 1+types*side**2+2*group
                b = a+1
                eligible = (slot%15-t//2)%15 < 7
                equal = t >= 2 and (eligible ^ bool(t%2))
                if equal:
                    if not (slot%15)%2:
                        a, b = -a, -b
                else:
                    a = -a
                rows.append((pivot if slot < 15 else -pivot, a, b))
    return rows


def named_readouts():
    rng = Random(6001)
    scores = lifted = 0
    summaries = []
    for side, types in ((1, 64), (3, 40), (7, 38)):
        rows = grid_host(side, types)
        model = ExteriorComponents(rows)
        assert distinct_component_slots(model) and nx.is_connected(model.interaction)
        desired = best_cut_pairs(model, 2)
        assert all(set(menu) == {(0, 0), (1, 1)} for menu in desired.values())
        instance = BinaryMenus(model, desired)
        word = instance.perfect_word()
        assert word is not None and literal_score(rows, word) == 0
        equal_pairs = Counter()
        false_pairs = Counter()
        for p, a, b in rows:
            first, second = word[abs(a)]^(a < 0), word[abs(b)]^(b < 0)
            equal_pairs[p] += first == second
            false_pairs[p] += first == second == 0
        joint_equal = F(sum(equal_pairs[p]*equal_pairs[-p] for p in model.pivots),
                        225*len(model.pivots))
        assert sum(false_pairs[p]*false_pairs[-p] for p in model.pivots) == 0
        assert joint_equal > F(9,64)
        exterior = {v for sites in model.sites.values() for v in sites}
        naked = [literal_score(rows, optimal_word(rows, dict.fromkeys(exterior, b))) for b in (0, 1)]
        assert min(naked)*32 >= 3*len(rows)
        # The four-variable exterior pair parity equation reduces to one bit per group.
        # Around two pivot and two group names there is a signed inconsistent four-cycle.
        equations = {(abs(p), abs(a)): int((p < 0) ^ (a < 0) ^ (b < 0))
                     for p, a, b in rows}
        first = {a: sign for (p, a), sign in equations.items() if p == 2}
        second = {a: sign for (p, a), sign in equations.items() if p == 3}
        assert len({first[a]^second[a] for a in first.keys() & second.keys()}) == 2
        received, _ = transformed(rows, rng)
        recovered = ExteriorComponents(received)
        witness = BinaryMenus(recovered, best_cut_pairs(recovered, 2)).perfect_word()
        assert witness is not None and literal_score(received, witness) == 0
        scores += 4*len(rows)
        if side == 1:
            for decorated in (False, True):
                native = [r for packet in print_native(rows, decorated)[2] for r in packet]
                shuffled, _ = transformed(native, rng)
                result = native_cut_pair_word(shuffled, 2)
                assert result is not None and literal_score(shuffled, result) == 0
                lifted += len(native)
        summaries.append((len(rows), *naked, str(joint_equal)))
    return scores, lifted, summaries


def menu_scores():
    # One genuine interacting instance per trial. Preserve positions even for repeated scopes.
    rng = Random(517)
    cases = scores = dominated = 0
    for _ in range(48):
        rows = []
        for p in (1, 2, 3):
            for slot in range(4):
                a = 4+2*slot
                b = a+1
                rows.append((p if slot < 2 else -p, a if rng.getrandbits(1) else -a,
                             b if rng.getrandbits(1) else -b))
        model = ExteriorComponents(rows, half=2)
        menus = {c: [tuple(rng.randrange(2) for _ in sites) for _ in range(2)]
                 for c, sites in model.sites.items()}
        instance = BinaryMenus(model, menus)
        variables = sorted(model.pivots | set(instance.flags.values()))
        minimum = len(rows)
        for values in product((0, 1), repeat=len(variables)):
            assignment = dict(zip(variables, values))
            actual, word = instance.read(assignment)
            assert actual == literal_score(instance.clauses, assignment) == literal_score(rows, word)
            edges = instance.signed_edges()
            spins = {0: 0} | assignment
            assert sum(spins[a]^spins[b] == parity for a,b,parity in edges) == 2*(len(instance.clauses)-actual)
            minimum = min(minimum, actual)
            scores += len(rows)
        full_best = len(rows)
        for choices in product(*menus.values()):
            exterior = {v: bit for (c, sites), bits in zip(model.sites.items(), choices)
                        for v, bit in zip(sites, bits)}
            full_best = min(full_best, literal_score(rows, optimal_word(rows, exterior)))
        assert full_best == minimum and (instance.perfect_word() is not None) == (minimum == 0)
        cases += 1
        dominated += sum(2-len(minimal_entries(model.sites[c], model.by_component[c], m))
                         for c, m in menus.items())
    return cases, scores, dominated


def all_odd_comparison():
    # Four sites per position. Native truth bits are interpreted after the literal signs.
    q = F(1, 4)-F(1, 3840)
    honest = (0, 0, 1, 1)
    cycle = ((0, 1), (1, 2), (2, 3), (3, 0))
    edge_mass = Counter()
    passes = 0
    for active, equal, orientation in product((0, 1), repeat=3):
        for a, b in cycle:
            if honest[a]^honest[b] != active^int(not equal):
                continue
            flip_a, flip_b = orientation, orientation ^ int(not equal)
            weight = (2*q if equal else 1-2*q)/8
            assert ((1-active)^(honest[a]^flip_a)^(honest[b]^flip_b)) == 1
            edge_mass[a, b, equal] += weight
            passes += 1
    assert edge_mass.total() == 1
    for edge in cycle:
        assert edge_mass[*edge, 0] > edge_mass[*edge, 1]
    for x in product((0, 1), repeat=4):
        mixed = sum(wt for (a,b,equal),wt in edge_mass.items() if x[a]^x[b] == equal)
        assert (mixed == 1-2*q) == (len(set(x)) == 1)
    cost = common_price(15, q)
    assert cost > F(3, 32)+F(1, 30000)
    # Exhaust complete signed stars at half-degree two, independently of the binomial recurrence.
    atoms = [((i, j), 1-2*q if i != j else q) for i,j in ((0,1),(0,0),(1,1))]
    visited = 0
    for flags in product((0,1), repeat=4):
        mean = F(0)
        for table in product(atoms, repeat=4):
            prob = F(1)
            hits = []
            for k, ((a,b), wt) in enumerate(table):
                prob *= wt
                hits.append(a == b == flags[k])
            mean += prob*min(sum(hits[:2]),sum(hits[2:]))/4
            visited += 1
        assert mean == common_price(2,q)
    return passes, visited, float(cost)


def third_choice():
    rng = Random(381)
    tested = 0
    for banned in (range(7), range(8)):
        rows = []
        menus = {}
        fresh = 4
        for forbidden in banned:
            sites = tuple(range(fresh, fresh+4))
            fresh += 4
            menus[-sites[0]] = ((0,0,1,1), (1,0,0,1), (1,1,0,0))
            for i, (a,b) in enumerate(zip(sites,sites[1:])):
                p = i+1
                rows.append((-p if forbidden>>i & 1 else p, a, b))
        rows = pad(rows,(1,2,3),fresh)
        model = ExteriorComponents(rows)
        assert distinct_component_slots(model)
        entries = {c:menus.get(c,[(1,)*len(sites)]) for c,sites in model.sites.items()}
        for pword in product((0,1),repeat=3):
            pivots = dict(zip(range(1,4),pword))
            score = sum(min(literal_score(model.by_component[c], pivots|dict(zip(sites, x)))
                            for x in entries[c]) for c,sites in model.sites.items())
            assert score == int(sum(v<<i for i,v in enumerate(pword)) in banned)
            tested += len(rows)
        try:
            BinaryMenus(model, entries)
        except ValueError as err:
            assert "more than two" in str(err)
        else:
            raise AssertionError("three incomparable choices were silently discarded")
        full = {v:rng.randrange(2) for v in model.pivots}
        full.update({v:1 for sites in model.sites.values() for v in sites})
        assert literal_score(rows,full) == 0
    return tested


def forest_menu_control():
    # Four signings on each exterior pair. Each row has its own boundary pivot.
    rows = [(i+1, a*s, b*t) for i, ((a, b), (s, t)) in enumerate(product(
        combinations(range(1, 5), 2), product((1, -1), repeat=2)))]
    incident = [[i for i, (_, a, b) in enumerate(rows) if v in (abs(a), abs(b))]
                for v in range(1, 5)]
    words = list(product((0, 1), repeat=4))
    critical = [sum(1 << i for i, (_, a, b) in enumerate(rows)
                    if x[abs(a)-1] == (a < 0) and x[abs(b)-1] == (b < 0)) for x in words]
    counts = [0]*16
    for picks in product(*incident):
        active = 0
        for i in picks:
            active |= 1 << i
        legal = [i for i, forbidden in enumerate(critical) if not (active & forbidden)]
        assert legal
        for i in legal:
            counts[i] += 1
    assert counts == [9**4]*16
    for i, forbidden in enumerate(critical):
        feasible = [j for j, bad in enumerate(critical) if bad & ~forbidden == 0]
        assert feasible == [i]
    eta = F(1, 2**25)
    mass_exempt = 64*58*eta
    margin = common_price(15,F(1,4))-F(3,32)-80*eta
    assert margin > F(15,100000) and mass_exempt < F(1,8000)
    ratio = F(47,50)
    assert (F(3,32)-(1-ratio)*(1+32*eta)/2)/ratio == F(51,752)-F(48,47)*eta
    return 12**4, min(counts), float(margin), float(mass_exempt)


if __name__ == "__main__":
    print("outer maximum atoms, trim tests and retained/all injective stars", outer_filter())
    print("signed binary graphs, local corner masks and pinned native rows", local_projections())
    print("binary menu fixtures, literal scores and dominated choices", menu_scores())
    print("three-choice conditional row scores", third_choice())
    print("feasible pseudoforest boundaries, one-word coverage and budgets", forest_menu_control())
    print("all-odd slot tokens, complete masked words and hard-menu loss", all_odd_comparison())
    print("named old/native rows and both global-complement losses", named_readouts())
