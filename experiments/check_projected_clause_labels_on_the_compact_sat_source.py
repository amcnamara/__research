"""Direct signed clauses, exact collision prices, public planar recovery and native readout."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from odd_right_labels_for_conditioned_folded_sat_queries import local_word, project
from projected_clause_labels_on_the_compact_sat_source import (
    ClauseLabelSource, collision_limits, complete_from_local_labels, complete_tuple_price,
    gain_coefficients, power_enclosure, profile_moment, tuple_price_enclosure,
)


def direct_price(b, e):
    a, c = (1-e)*(1+b)/4, (1-e)*(1-b)/4
    x = [comb(15, i)*a**i*(1-a)**(15-i) for i in range(16)]
    y = [comb(15, j)*c**j*(1-c)**(15-j) for j in range(16)]
    return sum(min(i, j)*s*t for i, s in enumerate(x) for j, t in enumerate(y))/30


def scalar_checks():
    count = 0
    for e in (F(0), F(1, 8), F(1, 2**25), F(1, 2)):
        baseline, gain = gain_coefficients(e)
        for i in range(-20, 21):
            b = F(i, 20)
            assert direct_price(b, e) == baseline-sum(c*b**(2*j) for j, c in enumerate(gain, 1))
            count += 1
    necessary, sufficient, bernstein = collision_limits()
    assert bernstein[-1] == F(27065987806868645, 2**58)
    assert bernstein[0] == F(44814046060476615, 2**58)
    assert min(a-b for a, b in zip(bernstein, bernstein[1:])) > F(1, 500)
    assert necessary > F(97999, 10**8) and sufficient < F(165753, 10**8)
    lo, _ = power_enclosure(1-F(32, 5*10000), 10000, 80)
    assert lo > sufficient
    # exp(6.932)>1/.00097999, by a finite positive Taylor lower sum.
    x = F(1733, 250)
    positive, term = F(1), F(1)
    for i in range(1, 30):
        term *= x/i
        positive += term
    assert positive*necessary > 1
    return count, float(necessary), float(sufficient)


def direct_moments(counts, u):
    moments = [0]*16
    tests = 0
    for types in product(range(3), repeat=u):
        address_weight = prod(counts[i] for i in types)
        weights = [prod((i if z >> j & 1 else 5-i) for j, i in enumerate(types))
                   for z in range(1 << u)]
        for f in range(1 << (1 << u)):
            value = sum((-v if f >> j & 1 else v) for j, v in enumerate(weights))
            power = 1
            for j in range(1, 16):
                power *= value*value
                moments[j] += address_weight*power
            tests += 1
    worlds = sum(counts)**u * (1 << (1 << u))
    for j in range(1, 16):
        expected = F(moments[j], worlds*5**(2*u*j))
        assert profile_moment(counts, u, j) == expected
    return tests


def ring_profiles(n, j):
    triples = [tuple((i+k) % n+1 for k in range(3)) for i in range(n)]
    triples += [tuple(2*(i+k+d) % n+1 for k in range(3))
                for d in (0, 1) for i in range(0, n, 3)]
    gauge = {i: int((i*i+3*i+1) % 13 < 5) for i in range(1, n+1)}
    rows = [tuple(-v if gauge[v] else v for v in t) for t in triples]
    model = ClauseLabelSource(rows)
    assert all(w == 1 for w in model.weights.values())
    baseline = {v: 1-bit for v, bit in gauge.items()}
    policies = []
    for copies, sites in ((1, 3*j), (2, 2*j)):
        labels = model.nearest_labels(baseline)
        for v in range(1, sites+1):
            for delta in range(copies):
                scope = tuple(sorted(triples[(v-1-delta) % n]))
                labels[scope] ^= 1 << scope.index(v)
        counts, majority, old_loss = model.consensus(labels)
        assert majority == baseline and old_loss == 0
        want = (n-sites, sites, 0) if copies == 1 else (n-sites, 0, sites)
        assert counts == want
        policies.append(labels)
    return model, policies


def equal_collision():
    u = 128
    model, policies = ring_profiles(879, 48)
    pair = [model.consensus(labels)[0] for labels in policies]
    assert profile_moment(pair[0], u, 1) == profile_moment(pair[1], u, 1)
    original = [tuple_price_enclosure(counts, u, 52) for counts in pair]
    eta = F(1, 2**25)
    print_error = 55*eta + eta**2/(4*(1-eta))
    assert original[0][1]+print_error < F(3, 32) < original[1][0]-print_error
    u0, j = 50_000_000_001, 4305
    n = 600*u0+3
    counts = [(n-3*j, 3*j, 0), (n-2*j, 0, 2*j)]
    # Collision is equal as a base before raising it to the very large u.
    assert profile_moment(counts[0], 1, 1) == profile_moment(counts[1], 1, 1)
    limits = [tuple_price_enclosure(s, u0, 52) for s in counts]
    stability = 485*F(1, 2*10**9)+485*F(1, u0)
    assert limits[0][1]+print_error+stability < F(3, 32)
    assert limits[1][0]-print_error-stability > F(3, 32)
    return [float(a) for a, _ in original], [float(a) for a, _ in limits]


def grid_source(side, rng):
    # Put one private variable on each grid edge. A one-incidence planar cap has
    # four fresh sites, one port triple and the weighted faces of a tetrahedron.
    next_name = side**2+1
    scopes = []
    for y, x in product(range(side), repeat=2):
        v = y*side+x+1
        for other in ([v+1] if x+1 < side else []) + ([v+side] if y+1 < side else []):
            scopes.append((v, other, next_name))
            next_name += 1
    degrees = Counter(v for s in scopes for v in s)
    for port, degree in sorted(degrees.items()):
        for _ in range(5-degree):
            a, b, c, d = range(next_name, next_name+4)
            next_name += 4
            scopes.extend([(port, a, b), (b, c, d), (b, c, d), (a, c, d),
                           (a, c, d), (a, b, d), (a, b, c)])
    plant = {v: rng.randrange(2) for v in range(1, next_name)}
    rows = []
    for scope in scopes:
        scope = tuple(sorted(scope))
        forbidden = rng.randrange(7)
        forbidden += forbidden >= local_word(scope, plant)
        row = [(-v if forbidden >> j & 1 else v) for j, v in enumerate(scope)]
        rng.shuffle(row)
        rows.append(tuple(row))
    rng.shuffle(rows)
    assert literal_score(rows, plant) == 0
    return ClauseLabelSource(rows), plant


def shared_slices():
    # A raw mask may have two different completing conjunctions on the very same scope.
    tables = 0
    for f1, f2 in product(range(8), repeat=2):
        if f1 == f2:
            continue
        domains = [255 ^ (1 << f) for f in (f1, f2)]
        for y in set(range(8))-{f1, f2}:
            shared = {}
            for domain in domains:
                for mask in range(256):
                    if mask & ~domain:
                        continue
                    canonical = min(mask, domain ^ mask)
                    raw = (canonical >> y) & 1
                    assert ((mask >> y) & 1) == (raw ^ (mask != canonical))
                    assert shared.setdefault(canonical, raw) == raw
                    tables += 1
    return tables


@cache
def disjoint_domain(forbidden):
    return sum(1 << y for y in range(512)
               if all(((y >> (3*j)) & 7) != f for j, f in enumerate(forbidden)))


@cache
def forced_projection(f, coords):
    return sum(1 << y for y in range(512) if not (f >> project(y, coords) & 1))


def same_comparison_trace(rng):
    model, policies = ring_profiles(879, 48)
    v = 3
    incident = []
    for row in model.rows:
        scope = tuple(sorted(map(abs, row)))
        if v in scope:
            forbidden = local_word(scope, {abs(t): int(t < 0) for t in row})
            incident.append((scope, scope.index(v), forbidden))
    candidates = []
    for entries in product(incident, repeat=3):
        scopes, coords, forbids = map(tuple, zip(*entries))
        ys = [sum(labels[scope] << (3*i) for i, scope in enumerate(scopes))
              for labels in policies]
        zs = [project(y, coords) for y in ys]
        candidates.append((scopes, coords, forbids, ys, zs))
    for f in range(1, 128):
        eligible = [[i for i, (_, _, _, ys, zs) in enumerate(candidates)
                     if ys[0] != ys[1] and all(((f >> z) & 1) != bank for z in zs)]
                    for bank in (0, 1)]
        if all(len(indices) >= 5 for indices in eligible):
            break
    else:
        raise AssertionError("no legal two-bank control on the signed old source")

    rows, addresses = [], {}
    number = 32
    for p in range(1, number+1):
        marked = [rng.sample(indices, 5) for indices in eligible]
        other = rng.sample(sorted(set(range(125))-set(marked[0]+marked[1])), 20)
        for bank in (0, 1):
            picks = marked[bank]+other[10*bank:10*bank+10]
            for slot, pick in enumerate(picks):
                scopes, coords, forbids, ys, _ = candidates[pick]
                domain = disjoint_domain(forbids)
                first = rng.getrandbits(512) & domain
                forced = forced_projection(f ^ (255 if bank else 0), coords) & domain
                toggles = sum(1 << y for y in set(ys))
                if slot < 5:
                    assert not forced & toggles and ys[0] != ys[1]
                    first = (first | (1 << ys[1])) & ~(1 << ys[0])
                    flips = forced
                else:
                    flips = forced | toggles
                assert flips != domain and flips
                pair = []
                for j, mask in enumerate((first, first ^ flips)):
                    canonical = min(mask, domain ^ mask)
                    site = number+2*len(rows)+j+1
                    addresses[site] = (scopes, canonical, 0)
                    pair.append(site if canonical == mask else -site)
                rows.append((p if not bank else -p, *pair))
    assert len(addresses) == len({(s, m) for s, m, _ in addresses.values()})
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        physical, naming = transformed([r for block in blocks for r in block], rng)
        received = {abs(naming[v]): (s, m, int(naming[v] < 0))
                    for v, (s, m, _) in addresses.items()}
        scores = []
        for labels in policies:
            word, price = complete_from_local_labels(physical, labels, received)
            assert price.comparison_error == F(5, 9) and price.equal_counts == {(5, 5): number}
            assert price.failed_rows == literal_score(physical, word)
            scores.append(price.failed_rows)
        assert scores == [5*number, 0]
        reports.append((len(physical), *scores))
    return reports


def literal_trace(model, labels, plant, rng, number=64):
    incident = defaultdict(list)
    for row in model.rows:
        scope = tuple(sorted(map(abs, row)))
        forbidden = local_word(scope, {abs(v): int(v < 0) for v in row})
        for j, site in enumerate(scope):
            incident[site].append((scope, j, forbidden))
    pool = [v for v, rows in incident.items() if len({t[0] for t in rows}) >= 4]
    rows, addresses = [], {}
    for p in range(1, number+1):
        chosen = [rng.choice(pool) for _ in range(3)]
        f = rng.randrange(1, 128)  # Folded nonconstant table, top entry zero.
        scopes_seen = set()
        for slot in range(30):
            while True:
                selected = [rng.choice(incident[v]) for v in chosen]
                scopes, dims, forbidden = map(tuple, zip(*selected))
                if scopes not in scopes_seen:
                    break
            scopes_seen.add(scopes)
            domain = disjoint_domain(forbidden)
            bank = int(slot >= 15)
            forced = forced_projection(f ^ (255 if bank else 0), dims) & domain
            first = rng.getrandbits(512) & domain
            # Couple the optional coins directly at one genuine level: each position
            # is 1 in all 25 independent fair masks with probability 2^-25.
            optional = domain ^ forced
            for _ in range(25):
                optional &= rng.getrandbits(512)
            second = first ^ forced ^ optional
            pair = []
            named = []
            for j, raw in enumerate((first, second)):
                canonical = min(raw, domain ^ raw)
                site = number+2*len(rows)+j+1
                addresses[site] = (scopes, canonical, 0)
                pair.append(site if canonical == raw else -site)
                named.append(canonical)
            assert named[0] != named[1]
            rows.append((p if bank == 0 else -p, *pair))
    assert len(addresses) == len({(s, m) for s, m, _ in addresses.values()})
    perfect = model.nearest_labels(plant)
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        physical, naming = transformed([row for block in blocks for row in block], rng)
        received = {abs(naming[v]): (s, m, int(naming[v] < 0))
                    for v, (s, m, _) in addresses.items()}
        pair = []
        for policy in (labels, perfect):
            word, price = complete_from_local_labels(physical, policy, received)
            assert literal_score(physical, word) == price.failed_rows
            pair.append((price.failed_rows, price.comparison_error))
        assert 32*pair[0][0] < 3*len(rows) and pair[1][0] == 0
        reports.append((len(physical), pair))
    return reports


def planar_test():
    results = []
    for side in (3, 4, 6):
        model, plant = grid_source(side, Random(2383+side))
        for period in (2, 3, 5):
            labels, fit, report = model.planar_labels(period)
            profile, _, loss = model.consensus(labels)
            price = sum(w*(local_word(s, fit)^labels[s]).bit_count()
                        for s, w in model.weights.items())
            assert price == report["scored_loss"] <= report["omitted_range"]
            assert period*price <= 2*len(model.rows) and loss <= profile[1]+2*profile[2] <= price
            results.append((side, period, len(model.rows), price, loss, profile))
            if side == 4 and period == 3:
                sample = literal_trace(model, labels, plant, Random(9743))
    return results, sample


if __name__ == "__main__":
    print("Binomial prices and exact outward collision cutoffs:", scalar_checks())
    checked = sum(direct_moments(c, u) for c in ((3, 1, 2), (1, 2, 0)) for u in (1, 2, 3))
    assert all(tuple_price_enclosure((2, 1, 1), 3, 54, e)[0]
               <= complete_tuple_price((2, 1, 1), 3, e)
               <= tuple_price_enclosure((2, 1, 1), 3, 54, e)[1] for e in (F(0), F(1, 8)))
    print("All 15 moments from direct signed projections:", checked)
    print("Same-collision old policies at 128 and 50,000,000,001 repetitions:", equal_collision())
    print("Shared right evaluations under two coexisting conjunctions:", shared_slices())
    print("Equal measured comparisons and unequal native losses:", same_comparison_trace(Random(147)))
    bands, microscopic = planar_test()
    print("Public planar signed source fits (side, period, rows, distance, old loss, profile):", bands)
    print("Named complete ordinary and microscopic words:", microscopic)
