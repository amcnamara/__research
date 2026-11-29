"""Reproduce the directional TV, conditional collar comparison and signed native inputs."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from auditing_normalized_site_updates_on_signed_sat_rows import RetainedSiteUpdates
from check_correct_syndrome_thermal_weights import edge_errors
from check_full_restriction_temperature_margins import log_interval
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from overlapping_matching_error_patches import dependencies
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def four_cell_audit():
    costs = [sum(edge_errors(x << 1)) for x in range(8)]
    slopes = [sum(((s & v).bit_count() % 2) << (v-1) for v in range(1, 4)) for s in range(4)]
    words = list(product(range(8), repeat=4))
    losses = {x: sum(costs[v] for v in x) for x in words}
    seen, bad, good = set(), [], []
    for x in words:
        if x in seen:
            continue
        orbit = [tuple(v ^ s for v in x) for s in slopes]
        (bad if min(losses[y] for y in orbit) <= 6 else good).append(orbit)
        seen.update(orbit)
    assert (len(bad), len(good)) == (125, 899)
    a = dict.fromkeys(words, 0)
    for j, orbit in enumerate(good):
        a.update(dict.fromkeys(orbit, 1 + int(j < len(bad))))
    assert sum(a.values()) == len(words)

    directed, results = 0, []
    for w in (F(1), F(1, 2), F(1, 256)):
        masses = {x: w.numerator**losses[x] * w.denominator**(24-losses[x]) for x in words}
        norm = 16*sum(a[x]*masses[x] for x in words)
        excess = signed_test = 0
        for x in words:
            for site in range(16):
                cell, i = divmod(site, 4)
                y = list(x)
                y[cell] ^= (7, 1, 2, 4)[i]
                y = tuple(y)
                delta = max(0, losses[y] - losses[x])
                raw = masses[x]*w.numerator**delta
                flow, remainder = divmod(raw, w.denominator**delta)
                assert remainder == 0 and flow == min(masses[x], masses[y])
                excess += max(0, a[x]-a[y])*flow
                signed_test += a[x]*flow*((a[x] > a[y]) - (a[x] < a[y]))
                directed += 1
        assert excess == signed_test
        results.append(F(excess, norm))
    assert results[0] == F(1327, 8192)
    assert F('.31213') < results[-1] < F('.31215')
    return directed, [float(x) for x in results]


def log_bounds(x):
    """Scale the existing exact atanh enclosure to a moderate argument."""
    power = x.numerator.bit_length() - x.denominator.bit_length()
    scaled = x / F(2)**power
    if scaled < 1:
        scaled *= 2
        power -= 1
    assert 1 <= scaled < 2
    low2, high2 = log_interval(F(2))
    low, high = log_interval(scaled)
    shift = (power*low2, power*high2)
    return low+min(shift), high+max(shift)


def entropy_upper(p):
    return -p*log_bounds(p)[0] - (1-p)*log_bounds(1-p)[0]


def shell_constants():
    density, w = F(26, 25), F(1, 256)
    def probability(x):
        return (1-(1-2*F(62, 1)/F('62.4')*x)**60)/2
    grid = list(map(F, ('.001', '.002', '.005', '.01', '.025', '.05', '.1', '.5')))
    bounds = list(map(F, ('-.045', '-.084', '-.208', '-.329', '-.470', '-.389', '-.0236')))
    for l, u, cap in zip(grid, grid[1:], bounds):
        assert entropy_upper(u) + density*log_bounds(1-(1-w)*probability(l))[1] < cap
    p, q = probability(F('.0089')), F('.16')
    rate = q*log_bounds(q/p)[0] + (1-q)*log_bounds((1-q)/(1-p))[0]
    assert density*rate > F('.075') and entropy_upper(F('.0111')) < F('.0611')
    ln2, ln2_upper = log_bounds(F(2))
    assert entropy_upper(F('.001')) < F('.00791')
    assert F('.00791') + entropy_upper(F('.01')) < F('.065')
    assert F('.02')*log_bounds(F('.988')/F('.02'))[0] > F('.075')
    assert F('.070')-ln2+F('.371')*F('1.5') < -F('.044')
    assert F('.070')-F('.077')*F('1.5') < -F('.044')
    assert F('.020')/(density*8*ln2_upper)-F(1, 4096)-F(2, 10**6) > F('.0032')
    assert (ln2+F('.020'))/(density*8*ln2_upper) > F('.1236')
    return len(bounds), float(density*rate)


def finite_coset_edits():
    sites = 8
    words = range(1 << sites)
    forms = [3, 6, 12, 24, 48, 96, 192, 129]
    centers = (0, 255, 15, 240)
    holes = {x for x in words if min((x^v).bit_count() for v in centers) <= 1}
    doubles = {x^51 for x in holes}
    assert holes.isdisjoint(doubles)
    a = [1 - (x in holes) + (x in doubles) for x in words]
    assert sum(a) == len(words)
    projections = checks = 0
    named = [1 << i for i in range(sites)] + forms
    for first, second in combinations(named, 2):
        def report(x):
            return (x & first).bit_count()%2 + 2*((x & second).bit_count()%2)
        if {report(x) for x in centers} != {report(x) for x in words}:
            continue
        counts = Counter(report(x) for x in words)
        changed = Counter()
        for x in words:
            changed[report(x)] += a[x]
        assert counts == changed
        projections += 1
    moves = [v for v in words if 1 <= v.bit_count() <= 2]
    for h, w in product((0, 1, 37, 255), (F(1), F(2, 3), F(1, 256))):
        loss = [sum(((x & mask).bit_count() ^ (h >> i)) & 1 for i, mask in enumerate(forms))
                for x in words]
        weight = [w**v for v in loss]
        total = sum(a[x]*weight[x] for x in words)
        for move in moves:
            residual = F(0)
            collar_mass = F(0)
            for x in words:
                y = x ^ move
                # Heat bath on the two endpoints of this block involution.
                forward = a[x]*weight[x]*weight[y]/(weight[x]+weight[y])
                reverse = a[y]*weight[y]*weight[x]/(weight[y]+weight[x])
                if a[x] > a[y]:
                    residual += forward-reverse
                    collar_mass += a[x]*weight[x]
                assert 2*abs(forward-reverse) >= min(weight[x],weight[y])*abs(a[x]-a[y])
            assert 0 < residual/total <= collar_mass/total <= 1
            translated = [a[x ^ move]*weight[x]/total for x in words]
            actual = [a[x]*weight[x]/total for x in words]
            mass = sum(translated)
            delta = sum(abs(p-q) for p,q in zip(translated, actual))/2
            direct = sum(actual[x] * w**(loss[x ^ move]-loss[x]) for x in words)
            assert mass == direct and abs(mass-1) <= 2*delta
            assert sum(abs(p/mass-q) for p,q in zip(translated, actual))/2 <= 2*delta
            touched = sum((mask & move).bit_count()%2 for mask in forms)
            assert delta <= 2 * residual/total / w**touched
            checks += 1
    return projections, checks


def local_drift():
    words = range(8)
    masks = (1, 3, 6, 5, 7)
    cases = paths = api = 0
    rng = Random(143)
    for h, w in product((0, 3, 17, 31), (F(1), F(2, 3), F(1, 256))):
        law = RetainedSiteUpdates([(v, (h>>j)&1) for j, v in enumerate(masks)], 3)
        energy = [sum(law.miss(x, j) for j in range(len(masks))) for x in words]
        for order in permutations(range(3)):
            cut = 0
            widths = []
            for site in order:
                widths.append(sum(bool(v & cut) and bool(v & ~cut) for v in masks))
                cut |= 1 << site
            assert law.cut_width(order) == max(widths)
            assert law.certified_steps(order, 8) >= 2*len(order)**2 * 256**(2*max(widths))
        for x, i in product(words, range(3)):
            assert law.loss_change(x, i) == energy[x^(1<<i)] - energy[x]
        def evolve(test):
            result = list(test)
            for x, i in product(words, range(3)):
                y = x ^ (1 << i)
                result[x] += w**max(0, energy[y]-energy[x])*(test[y]-test[x])/6
            return result
        starting = [w**v * (1+(x%5)) for x, v in enumerate(energy)]
        norm = sum(starting)
        value = [F(v, len(masks)) for v in energy]
        tests = [value]
        for horizon in range(1, 7):
            tests.append(evolve(tests[-1]))
            test = [sum(level[x] for level in tests[:-1])/horizon for x in words]
            after = evolve(test)
            local = sum(starting[x]*(test[x]-after[x]) for x in words)/norm
            long = sum(starting[x]*(value[x]-tests[-1][x]) for x in words)/norm
            assert local*horizon == long
            cases += 1
        for x, y, order in product(words, words, permutations(range(3))):
            z = x
            prefix = 0
            for i in order:
                v = (x & prefix) | (y & ~prefix)
                assert x == (v & prefix) | (z & ~prefix)
                c = sum(bool(row & prefix) and bool(row & ~prefix) for row in masks)
                assert energy[z]+energy[v] <= energy[x]+energy[y]+2*c
                prefix |= 1 << i
                z = (y & prefix) | (x & ~prefix)
                paths += 1
        for _ in range(8):
            assert law.orientation_trial(lambda rows, n, weight, coins: coins.getrandbits(n),
                                         6, rng) in (-1, 0, 1)
            api += 1
    return cases, paths, api


def balanced_native_control():
    n, m = 100, 104
    scopes = [{(j+i) % n for i in range(60)} for j in range(n)]
    rng = Random(317)
    even_names, odd_names = list(range(0, n, 2)), list(range(1, n, 2))
    rng.shuffle(even_names)
    rng.shuffle(odd_names)
    left = [set(even_names[:30]), set(even_names[-30:])]
    right = [set(odd_names[:30]), set(odd_names[-30:])]
    scopes.extend(a | b for a, b in product(left, right))
    assert len({frozenset(s) for s in scopes}) == m and all(len(s) == 60 for s in scopes)
    masks = [sum(1 << site for site in s) for s in scopes]
    deps = dependencies(masks)
    even = next(pair for pair in combinations(range(m), 2)
                if any(sum((d >> j)&1 for j in pair)%2 for d in deps))
    graph = nx.Graph()
    graph.add_edges_from((j, m+i) for j, s in enumerate(scopes) for i in s)
    tour = list(nx.eulerian_circuit(graph, source=0))
    steps = []
    for i in range(0, len(tour), 2):
        u, site = tour[i]
        same, v = tour[i+1]
        assert same == site and u < m <= site and v < m
        steps.append((u, site+1, v))
    marks = {}
    for j, (u, site, v) in enumerate(steps):
        if u not in even:
            marks.setdefault(u, j)
    stops = sorted(marks.values())
    reverse = {i for lo, hi in zip(stops[::2], stops[1::2]) for i in range(lo, hi)}
    slots = [[] for _ in scopes]
    for j, (u, site, v) in enumerate(steps):
        if j in reverse:
            u, v = v, u
        slots[u].append(site)
        slots[v].append(-site)
    counts = Counter(x for star in slots for x in star)
    assert all(counts[site] == counts[-site] for site in counts)
    clauses = []
    raw = {m+i+1: 1 for i in range(n)}
    for j, star in enumerate(slots):
        pos, neg = [v for v in star if v>0], [v for v in star if v<0]
        assert len(neg) in ((30,) if j in even else (29, 31))
        pairs = list(zip(pos, neg))
        surplus = (pos if len(pos)>len(neg) else neg)[len(pairs):]
        if surplus:
            pairs.append(tuple(surplus))
        p = j+1
        raw[p] = int(len(neg) != 31)
        clauses.extend((p if i<15 else -p, a, b) for i, (a,b) in enumerate(pairs))
    outcomes = []
    rng = Random(712)
    for decorated in (False, True):
        printed = print_native(clauses, decorated)[2]
        hidden, names = transformed([r for packet in printed for r in packet], rng)
        source, kind, coord = recover_printed_junctions(hidden)
        model = SignedFourChecks(source)
        rhs = odd_target(model.model.rows, model.pivots)
        pos = {p:j for j,p in enumerate(model.pivots)}
        for j, star in enumerate(scopes):
            p = abs(names[j+1])
            assert {abs(v) for v in model.slots[p]} == {abs(names[m+i+1]) for i in star}
            gauge = sum(names[m+i+1]<0 for i in star) % 2
            assert (rhs >> pos[p]) & 1 == gauge ^ (j in even)
        word = {abs(names[v]): value ^ (names[v]<0) for v,value in raw.items()}
        _physical_word(hidden, source, kind, coord, word, 0)
        assert kind == decorated
        outcomes.append((len(hidden), len(model.pivots), len(model.sites)))
    return outcomes


if __name__ == "__main__":
    print("Four-cell directed comparisons and normalized TV", four_cell_audit(), flush=True)
    print("Endpoint intervals and collar exponent", shell_constants(), flush=True)
    print("Exactly calibrated windows and block heat-bath residuals", finite_coset_edits(), flush=True)
    print("Telescoping means, path splices, sampled trials", local_drift(), flush=True)
    print("Shuffled native rows, signed stars, exterior sites at zero loss", balanced_native_control())
