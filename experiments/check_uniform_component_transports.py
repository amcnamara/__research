"""Literal scores, all cube transports, affine controls and compact-source read budgets."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from coupling_uniform_words_on_exterior_components import (
    OPPOSITE, SAME, UniformComponentTransports, available_pairs, binomial_weights,
    minimum_uniform_atoms, physical_transport_word, solve_pair,
)
from descending_crossed_pairs_on_the_named_exterior import FOUR_SITE
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from packing_extreme_pivot_profiles import H0


PERMUTATION = (0, 1, 6, 2, 5, 7, 3, 4)
EDGES = [(x, x ^ (1 << i)) for x in range(8) for i in range(3) if not (x >> i) & 1]
ALLOWED = [(a, b) for a, b in product(EDGES, repeat=2)
           if {PERMUTATION[x] for x in a}.isdisjoint(b)]
ACTIVE = ALLOWED + [((0, 1), (1, 3))]
PERIOD = 135


def cube_checks():
    assert len(ALLOWED) == 75 and len(ACTIVE) == 76
    cost = [[sum(x in a and y in b for a, b in ACTIVE) for y in range(8)] for x in range(8)]
    all_scores = Counter(sum(cost[x][y] for x, y in enumerate(g))
                         for g in permutations(range(8)))
    affine = Counter()
    for b in range(8):
        for u, v, w in permutations(range(1, 8), 3):
            if u ^ v == w:
                continue
            g = [b ^ (u if x & 1 else 0) ^ (v if x & 2 else 0) ^ (w if x & 4 else 0)
                 for x in range(8)]
            affine[sum(cost[x][y] for x, y in enumerate(g))] += 1
    assert (sum(all_scores.values()), min(all_scores), all_scores[1]) == (40320, 1, 1)
    assert (sum(affine.values()), min(affine), affine[18]) == (1344, 18, 3)
    assert minimum_uniform_atoms(cost) == tuple(enumerate(PERMUTATION))
    scores = [H0 - FOUR_SITE * Q(len(ACTIVE) - 2*z, PERIOD) for z in (1, 18)]
    assert scores[0] < Q(3, 32) < scores[1] - Q(1, 10*2160)
    assert scores[0] + Q(1, 50000) < Q(3, 32) < scores[1]-Q(1, 10*4320)-Q(1, 50000)
    threshold = (scores[1]-Q(3, 32))/(scores[1]-scores[0])
    assert threshold == Q(27320540971809685, 53183901077819534)
    projections = 0
    spaces = {frozenset({0})}
    for _ in range(6):
        following = set()
        for space in spaces:
            for v in range(1, 64):
                if v not in space:
                    following.add(space | {v ^ w for w in space})
        spaces = following
        for space in spaces:
            if len({v & 7 for v in space}) < 8 or len({v >> 3 for v in space}) < 8:
                continue
            remaining = set(range(64))
            while remaining:
                shift = min(remaining)
                coset = {shift ^ v for v in space}
                remaining -= coset
                cost_sum = sum(cost[v & 7][v >> 3] for v in coset)
                assert 8 * cost_sum >= 18 * len(coset)
                projections += 1
    return scores, projections


def tariffs_and_menus():
    count = 0
    for same in (True, False):
        tariff = 0
        n, m = (13, 15) if same else (14, 14)
        for i, a in enumerate(binomial_weights(n)):
            for j, b in enumerate(binomial_weights(m)):
                def price(x, y):
                    return min(i+x+same*y, j+(not same)*y)
                diff = price(1, 1) - price(0, 1) - price(1, 0) + price(0, 0)
                expected = -int(j == i+1) if same else int(i == j)
                assert diff == expected
                tariff += a*b*diff
                count += 1
        assert tariff == (SAME if same else OPPOSITE)
    assert Q(OPPOSITE, 4**28 * 480) == FOUR_SITE
    rng = Random(40217)
    matchings = 0
    # A two-site word against a three-site word also tests cloning the smaller alphabet.
    for k in range(8):
        a_sites, b_sites = (1, 2), (3, 4, 5)
        data = {}
        for p in range(6, 18):
            t, u = rng.sample(b_sites, 2)
            raw = [(p, 1, 2), (p, t, u)]
            data[p] = [tuple(v * rng.choice((-1, 1)) for v in row) for row in raw]
        plan = solve_pair((a_sites, b_sites), data)
        assert Counter(x for x, _ in plan.atoms) == dict.fromkeys(range(4), 2)
        assert Counter(y for _, y in plan.atoms) == dict.fromkeys(range(8), 1)
        def hit(row, bits, sites):
            return all(((bits >> sites.index(abs(v))) & 1) == (v < 0) for v in row[1:])
        cost = [[sum((SAME if a[0]*b[0] > 0 else OPPOSITE)
                     * hit(a, x, a_sites) * hit(b, y, b_sites) for a, b in data.values())
                 for y in range(8)] for x in range(4)]
        direct = min(sum(cost[x % 4][y] for x, y in enumerate(perm))
                     for perm in permutations(range(8)))
        assert sum(cost[x][y] for x, y in plan.atoms) == direct
        baseline = sum(SAME if a[0]*b[0] > 0 else OPPOSITE for a, b in data.values())
        assert plan.gain == (Q(baseline, 16) - Q(direct, 8))/4**28
        matchings += 40320
    menu_checks = 0
    for _ in range(100):
        at = {p: dict.fromkeys(rng.sample(range(9), 5)) for p in range(10)}
        menu = available_pairs(at, dict.fromkeys(range(9), 3), 3, 2)
        for p, parts in at.items():
            present = [set(e) for e, hit in menu.items() if p in hit]
            assert all(a & b for a, b in combinations(present, 2))
            menu_checks += len(present)
    return count, matchings, menu_checks


def signed_cube_row(p, sites, edge):
    x, y = edge
    flat = [j for j in range(3) if not ((x ^ y) >> j) & 1]
    return (p,) + tuple(-sites[j] if x & (1 << j) else sites[j] for j in flat)


def slope_instance(q, columns, repeats, seed):
    """columns=q gives the full field family; a few columns permit literal physical replays."""
    m = PERIOD*repeats
    assert 0 < columns <= q and 30 < q and m < q
    assert all(q % i for i in range(2, int(q**.5)+1))
    rng = Random(seed)
    names, reference = {}, {}
    rows = []
    def sites(name, size):
        if name not in names:
            first = columns*m + 1 + len(reference)
            names[name] = tuple(range(first, first + size))
            reference.update(dict.fromkeys(names[name], 0))
        return names[name]
    pivots = {}
    for i, j in product(range(columns), range(m)):
        p = i*m+j+1
        used = {}
        if j % PERIOD < len(ACTIVE):
            pair = ACTIVE[j % PERIOD]
            used[0] = signed_cube_row(p, sites(('A', i), 3), pair[0])
            used[15] = signed_cube_row(-p, sites(('B', i), 3), pair[1])
        demanded = {int(slot == 0) for slot, row in used.items() if all(v > 0 for v in row[1:])}
        assert len(demanded) <= 1
        pivot = next(iter(demanded)) if demanded else rng.randrange(2)
        pivots[p] = pivot
        for slot in range(30):
            if slot in used:
                rows.append(used[slot])
                continue
            slope = 29 if slot == 0 else 30 if slot == 15 else slot if slot < 15 else slot-1
            a, b = sites((slope, (i+slope*j) % q), 2)
            # When the planted pivot literal is false, protect the all-zero exterior.
            signs = rng.randrange(1 if pivot == (slot >= 15) else 0, 4)
            rows.append((-p if slot >= 15 else p, -a if signs & 1 else a,
                         -b if signs & 2 else b))
    word = reference | pivots
    assert literal_score(rows, word) == 0
    return rows


def conditional_checks(law, rng):
    total = 0
    for plan in list(law.plans.values())[:2]:
        for p in list(plan.joint)[:6]:
            group = law.at[p]
            paired = set(v for part in plan.sites for v in part)
            single = {abs(v) for row in group.values() for v in row[1:]} - paired
            unknown = tuple(rng.sample(sorted(single), 4))
            fixed = {v: rng.randrange(2) for v in single if v not in unknown}
            observed = 0
            for atom, values in product(plan.atoms, product(range(2), repeat=len(unknown))):
                raw = fixed | dict(zip(unknown, values)) | plan.word(atom)
                demands = Counter(row[0] < 0 for row in group.values()
                                  if all(raw[abs(v)] == (v < 0) for v in row[1:]))
                observed += min(demands[0], demands[1])
                total += 1
            exact = Q(observed, len(plan.atoms) * (1 << len(unknown)))
            assert exact == Q(law.price(p, fixed), law.scale * 4**30)
    return total


def compact_bounds():
    delta = Q(40, 2**25)
    margin = H0 - Q(3, 32) - delta * (Q(1, 2) + Q(3 * 1024, 32))
    assert margin > Q(38, 10**6)
    # Directly compare cost on correlated Bernoulli rows against replacing one by a fresh row.
    tested = 0
    for size in range(2, 8):
        for mask in range(1 << size):
            values = [(mask >> i) & 1 for i in range(size)]
            q = Q(sum(values), size)
            for responses in range(1 << size):
                g = [(responses >> i) & 1 for i in range(size)]
                assert abs(sum((v-q)*a for v, a in zip(values, g))/size) <= q * (1-q)
                tested += 1
    # Count shared pairs in an explicit square-free pivot/component graph over a finite field.
    q = 13
    scopes = [{(j, (x+j*y) % q) for j in range(6)} for x, y in product(range(q), repeat=2)]
    counts = Counter(e for scope in scopes for e in combinations(sorted(scope), 2))
    assert max(counts.values()) == 1
    rng = Random(3152)
    names = sorted(set.union(*scopes))
    tests = 0
    for _ in range(30):
        resources = [set(rng.sample(names, rng.randrange(2, 9))) for _ in range(16)]
        charged = 0
        for scope in scopes:
            edges = {pair for pair in combinations(sorted(scope), 2)
                     if any(set(pair) <= r for r in resources)}
            cover = {e[0] for e in edges}
            assert all(len(r & (scope-cover)) <= 1 for r in resources)
            charged += len(cover)
            tests += 1
        assert charged <= sum(len(r)*(len(r)-1)//2 for r in resources)
    return tested, tests, margin


def main():
    scores, projections = cube_checks()
    print("40320 permutations, 1344 affine bijections, joint minima 1 and 18",
          [float(s) for s in scores], "surjective affine cosets", projections, flush=True)
    print("mixed tariffs, rectangular assignments, menu contacts", tariffs_and_menus(), flush=True)
    print("decouplings, square-free resource graphs, compact margin", compact_bounds(), flush=True)
    rng = Random(41241)
    for columns in (2, 3):
        rows = slope_instance(137, columns, 1, 7543+columns)
        ordinary, _ = transformed(rows, rng)
        law = UniformComponentTransports(ordinary)
        assert nx.is_connected(law.model.interaction)
        assert len(law.plans) == len(law.menu) == columns
        assert law.expected == scores[0] * len(rows)
        checked = conditional_checks(law, rng)
        score, raw = law.word()
        assert literal_score(ordinary, raw) == score < Q(3, 32)*len(rows)
        print("ordinary, columns, rows, score, conditional atoms", columns, len(rows), score, checked,
              flush=True)
        if columns == 2:
            signs = {(row[0], abs(row[1]), abs(row[2])) for row in rows}
            assert len(signs) == len(rows)
            mixed = [(p if i % 30 not in (1, 15) or (abs(p)-1) % 2 else -p, a, b)
                     for i, (p, a, b) in enumerate(rows)]
            uneven = UniformComponentTransports(mixed)
            assert uneven.plans and any(uneven.at[p][a][0]*uneven.at[p][b][0] > 0
                                        for p, (a, b, _) in uneven.special.items())
            extra = conditional_checks(uneven, rng)
            mixed_score, raw_mixed = uneven.word()
            assert literal_score(mixed, raw_mixed) == mixed_score
            print("mixed-bank conditional atoms and full ordinary score", extra, mixed_score,
                  flush=True)
            for decorated in (False, True):
                _, _, blocks = print_native(rows, decorated)
                incoming, _ = transformed([r for block in blocks for r in block], rng)
                physical_score, word, physical_law = physical_transport_word(incoming)
                assert physical_law.expected == law.expected
                assert literal_score(incoming, word) == physical_score < Q(3, 32)*len(rows)
                print("received microscopic rows and actual score", len(incoming), physical_score,
                      flush=True)


if __name__ == '__main__':
    main()
