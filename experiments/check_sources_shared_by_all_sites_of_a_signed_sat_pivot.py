"""Audit independent sources shared at whole pivots of the signed 15+15 SAT reduction."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import ceil
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

import networkx as nx
import numpy as np

from check_fair_pair_packing_on_the_registered_sat_socket_geometry import cost
from check_fair_radius_one_rules_on_registered_sat_stars import local_geometry, scaled_socket
from check_gaussian_witnesses_on_signed_ordinary_triples import sqrt_bounds
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, balanced_fallback
from matching_individual_pairs_on_linear_signed_sat_stars import fitted_matching, linear_banks
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from one_shore_majorities_on_numbered_sat_stars import priced_banks
from packed_numbered_words_on_physical_sat_conflicts import PackedNative

F = Fraction


def mixed_differences():
    """The other 58 literal slots enter only through intact counts and up to two mates."""
    values = defaultdict(set)
    checked = 0
    for kind in ('mates', 'same bank', 'opposite banks'):
        available = {'mates': (14, 15), 'same bank': (13, 15), 'opposite banks': (14, 14)}[kind]
        for left, right in product(range(available[0] + 1), range(available[1] + 1)):
            for mates in product((0, 1), repeat=0 if kind == 'mates' else 2):
                scores = []
                for x, y in product((0, 1), repeat=2):
                    a, b = left, right
                    if kind == 'mates':
                        a += x * y
                    elif kind == 'same bank':
                        a += x * mates[0] + y * mates[1]
                    else:
                        a += x * mates[0]
                        b += y * mates[1]
                    scores.append(min(a, b))
                difference = scores[0] - scores[1] - scores[2] + scores[3]
                values[kind].add(difference)
                checked += 1
    assert values == {'mates': {0, 1}, 'same bank': {-1, 0}, 'opposite banks': {0, 1}}
    return checked


def source_variance():
    """Condition on a private bit and project onto two independent, biased pivot sources."""
    weights = ((F(1, 3), F(2, 3)), (F(1, 4), F(3, 4)), (F(2, 5), F(3, 5)))
    cases = 0
    strict = 0
    for mask in range(256):
        for u, pu in enumerate(weights[0]):
            table = [[F((mask >> (4 * u + 2 * p + q)) & 1) for q in range(2)] for p in range(2)]
            row = [sum(weights[2][q] * table[p][q] for q in range(2)) for p in range(2)]
            col = [sum(weights[1][p] * table[p][q] for p in range(2)) for q in range(2)]
            mean = sum(weights[1][p] * row[p] for p in range(2))
            one = sum(weights[1][p] * (row[p] - mean)**2 for p in range(2))
            two = sum(weights[2][q] * (col[q] - mean)**2 for q in range(2))
            remainder = sum(weights[1][p] * weights[2][q]
                            * (table[p][q] - row[p] - col[q] + mean)**2
                            for p, q in product(range(2), repeat=2))
            assert pu * (one + two + remainder) == pu * mean * (1 - mean)
            strict += int(remainder > 0)
            cases += 1
    return cases, strict


def registered_bounds():
    d, target, mu = DEGREE, F(45, 16), cost(15, 15)
    lo, _ = sqrt_bounds(d)
    pure = mu - F(885, 2 * d)
    joint = mu - max(2 * mu / lo, F(885, 2 * d))
    pivot_read = 1 + 60 * (d - 1)
    pure_exponent = 2 * (pure - target)**2 / (225 * pivot_read)
    joint_exponent = 2 * (joint - target)**2 / (225 * max(d**2, pivot_read))
    assert d % 30 == 0 and pure > joint > F(2814138861, 10**9) > target
    assert joint_exponent > F(187, 10**23)
    assert pure > F(2816996363, 10**9) and pure_exponent > F(838, 10**18)
    assert 2 * mu / lo > F(885, 2 * d)
    print('Registered pure and joint floors', float(pure), float(joint),
          'tail coefficients', float(pure_exponent), float(joint_exponent),
          'first pure degree', 1 + (F(885, 2) // (mu - target)), flush=True)


def enumerate_shared_star():
    """Enumerate all 17 seed bits in an eight-site star, independently of the bank convolution."""
    rng = Random(4512)
    seeds = np.arange(1 << 17, dtype=np.uint32)
    results = []
    for _ in range(8):
        tables = []
        literal_sign = []
        full_truth = []
        for v in range(8):
            table = [0, 1] * 8
            rng.shuffle(table)
            tables.append(table)
            literal_sign.append(rng.randrange(2))
            address = (((seeds >> v) & 1) + 2 * ((seeds >> (v ^ 1)) & 1)
                       + 4 * ((seeds >> 16) & 1) + 8 * ((seeds >> (8 + v)) & 1))
            full_truth.append(np.array(table, dtype=np.uint8)[address] ^ literal_sign[v])
        for flip in (0, 1):
            critical = [(full_truth[i] == flip) & (full_truth[i+1] == flip)
                        for i in range(0, 8, 2)]
            loss = np.minimum(sum(c.astype(int) for c in critical[:2]),
                              sum(c.astype(int) for c in critical[2:]))
            enumerated = F(int(loss.sum()), len(seeds))
            grouped = F(0)
            for shared in (0, 1):
                rates = []
                for v in range(0, 8, 2):
                    hits = 0
                    for left, right, a, b in product((0, 1), repeat=4):
                        x = tables[v][left + 2*right + 4*shared + 8*a] ^ literal_sign[v]
                        y = tables[v+1][right + 2*left + 4*shared + 8*b] ^ literal_sign[v+1]
                        hits += x == y == flip
                    rates.append(F(hits, 16))
                grouped += priced_banks((rates[:2], rates[2:])) / 2
            assert enumerated == grouped
            results.append(enumerated)
    assert len(set(results)) > 8 and any(x != y for x, y in zip(results[::2], results[1::2]))
    return len(results) * len(seeds)


def star_incidence(rows):
    stars = defaultdict(list)
    sites = defaultdict(set)
    for row in rows:
        p, a, b = row
        pivot = abs(p)
        stars[pivot].append(row)
        sites[abs(a)].add(pivot)
        sites[abs(b)].add(pivot)
    return stars, sites


def disjoint_owners(stars):
    used = set()
    owners = {}
    for p, rows in stars.items():
        here = {abs(x) for _, a, b in rows for x in (a, b)}
        if used.isdisjoint(here):
            used.update(here)
            for _, a, b in rows:
                # With this shared bit, every selected row has opposite literal truths.
                owners[abs(a)] = p, int(a < 0)
                owners[abs(b)] = p, int(b > 0)
    return owners


def fallback_owners(rows):
    """Recover a shore, a common supplying pivot per block, and all relative literal signs."""
    stars, sites = star_incidence(rows)
    graph = nx.Graph((abs(a), abs(b)) for _, a, b in rows)
    if not nx.is_connected(graph) or not nx.is_bipartite(graph):
        raise ValueError("expected one connected bipartite exterior")
    colors = nx.bipartite.color(graph)
    for shore in (0, 1):
        support_groups = defaultdict(list)
        for x, color in colors.items():
            if color == shore:
                support_groups[frozenset(sites[x])].append(x)
        owners = {}
        for support, vertices in support_groups.items():
            pivot = min(support)
            vertices = set(vertices)
            if len(vertices) != 30:
                break
            signs = {}
            for p, a, b in stars[pivot]:
                end = a if abs(a) in vertices else b
                signs[abs(end)] = int((end < 0) ^ (p < 0))
            if signs.keys() != vertices:
                break
            owners.update({v: (pivot, signs[v]) for v in vertices})
        else:
            for p, star in stars.items():
                phases = set()
                for signed, a, b in star:
                    endpoint = a if colors[abs(a)] == shore else b
                    seed, gauge = owners[abs(endpoint)]
                    phases.add((seed, gauge ^ (endpoint < 0) ^ (signed < 0)))
                if len(phases) != 1:
                    break
            else:
                return owners
    raise ValueError("neither shore supports a common seed and a verified opposite-bank phase")


def shared_draw(sites, owners, rng):
    shared = {p: rng.randrange(2) for p in sorted({p for p, _ in owners.values()})}
    return {v: shared[owners[v][0]] ^ owners[v][1] if v in owners else rng.randrange(2)
            for v in sorted(sites)}


def priced_outputs(wire, word):
    results = [wire.word(word, flip) for flip in (0, 1)]
    scores = tuple(full.score(wire.rows) for full, _ in results)
    assert scores == tuple(estimated for _, estimated in results)
    return scores


def signed_fallback(degree):
    raw = tuple(balanced_fallback(degree))
    rng = Random(465)
    sites = sorted({abs(v) for _, a, b in raw for v in (a, b)})
    permuted = sites.copy()
    rng.shuffle(permuted)
    image = {u: v * rng.choice((-1, 1)) for u, v in zip(sites, permuted)}
    gauges = {abs(p): rng.choice((-1, 1)) for p, _, _ in raw}
    return [(p * gauges[abs(p)], image[abs(a)] * (1 if a > 0 else -1),
             image[abs(b)] * (1 if b > 0 else -1)) for p, a, b in raw]


class LocalTables:
    """Finite fair rules using two incident pivot bits and one or three exterior bits."""

    def __init__(self, graph, sites, paired):
        rng = Random(8083 + int(paired))
        self.seeds = {}
        self.pivots = {}
        self.tables = {}
        self.conditional = {}
        self.residual_variance = F(0)
        self.projected_variance = F(0)
        for v in sorted(sites):
            u_seeds = (v, *sorted(graph[v])) if paired else (v,)
            p_seeds = tuple(sorted(sites[v]))
            assert len(p_seeds) == 2
            self.seeds[v] = u_seeds
            self.pivots[v] = p_seeds
            total_u = 1 << len(u_seeds)
            table = [0, 1] * (2 * total_u)
            rng.shuffle(table)
            self.tables[v] = table
            for address in range(total_u):
                four = table[4 * address:4 * address + 4]
                mean = F(sum(four), 4)
                self.conditional[v, address, None, None] = mean
                self.residual_variance += mean * (1 - mean) / total_u
                for j, p in enumerate(p_seeds):
                    for bit in (0, 1):
                        prob = F(sum(four[i] for i in range(4) if (i >> j) & 1 == bit), 2)
                        self.conditional[v, address, p, bit] = prob
                        self.projected_variance += (prob - mean)**2 / (2 * total_u)
        assert self.projected_variance <= self.residual_variance <= F(len(sites), 4)

    def draw(self, rng):
        exterior = {v: rng.randrange(2) for v in sorted(self.seeds)}
        pivots = {p: rng.randrange(2) for p in sorted({p for pair in self.pivots.values() for p in pair})}
        result = {}
        for v, table in self.tables.items():
            addr = sum(exterior[u] << i for i, u in enumerate(self.seeds[v]))
            left, right = self.pivots[v]
            result[v] = table[4 * addr + pivots[left] + 2 * pivots[right]]
        return result

    def row_rates(self, p, a, b, seed):
        ends = abs(a), abs(b)
        universe = sorted(set(self.seeds[ends[0]]) | set(self.seeds[ends[1]]))
        masks = [[universe.index(s) for s in self.seeds[v]] for v in ends]
        critical = [F(0), F(0)]
        for index in range(1 << len(universe)):
            probs = []
            for v, positions, sign in zip(ends, masks, (a, b)):
                local = sum(((index >> pos) & 1) << i for i, pos in enumerate(positions))
                one = self.conditional[v, local, None if seed is None else p, seed]
                probs.append(one if sign < 0 else 1 - one)
            critical[0] += probs[0] * probs[1]
            critical[1] += (1 - probs[0]) * (1 - probs[1])
        return [c / (1 << len(universe)) for c in critical]

    def mean(self, stars, grouped):
        total = [F(0), F(0)]
        choices = (0, 1) if grouped else (None,)
        for pivot, rows in stars.items():
            for seed in choices:
                banks = [[[], []], [[], []]]
                for p, a, b in rows:
                    rates = self.row_rates(pivot, a, b, seed)
                    for orientation, rate in enumerate(rates):
                        banks[orientation][p < 0].append(rate)
                for orientation in (0, 1):
                    total[orientation] += priced_banks(banks[orientation]) / len(choices)
        return tuple(total)


def incumbent(wire):
    pair = matched_numbered_pair(iter_unpack('<iii', wire.rows), 4)
    scores = tuple(sum(not any(word[abs(v)] == (v > 0) for v in row)
                       for row in iter_unpack('<iii', wire.rows)) for word in pair.words)
    assert scores == pair.costs
    return pair.method, scores


def native(folder):
    mu = cost(15, 15)
    for family, raw in (('socket', scaled_socket()), ('fallback', signed_fallback(60))):
        readings = []
        for decorated in (False, True):
            path = folder / (family + ('-decorated.rows' if decorated else '-bare.rows'))
            digest = write_native(path, raw, decorated)
            wire = PackedNative(path)
            rows = wire.raw.rows
            stars, sites = star_incidence(rows)
            rng = Random(7712)
            baselines = {}
            if family == 'socket':
                graph, accepted_stars, _ = local_geometry(rows)
                assert accepted_stars == stars
                assert all(len(support) == 2 for support in sites.values())
                assert all(sites[abs(a)] & sites[abs(b)] == {abs(p)} for p, a, b in rows)
                # In this socket any two distinct pivots have at most one shared exterior.
                assert max(sum(q in sites[v] for v in {abs(x) for _, a, b in star for x in (a,b)})
                           for p, star in stars.items() for q in stars if q != p) == 1
                for paired in (False, True):
                    law = LocalTables(graph, sites, paired)
                    grouped, decoupled = law.mean(stars, True), law.mean(stars, False)
                    h = law.residual_variance
                    for true, split in zip(grouped, decoupled):
                        assert abs(true - split) <= F(59, 2) * law.projected_variance
                    if not paired:
                        assert decoupled == (mu * len(stars),) * 2
                    costs = [priced_outputs(wire, law.draw(rng)) for _ in range(4)]
                    baselines['joint' if paired else 'pure'] = (
                        tuple(map(float, grouped)), tuple(map(float, decoupled)), float(h), costs)
                owners = disjoint_owners(stars)
                selected = len({p for p, _ in owners.values()})
                assert selected >= ceil(F(len(stars), 1 + 60))
                packed = [priced_outputs(wire, shared_draw(sites, owners, rng)) for _ in range(3)]
                baselines['packed'] = selected, float(mu * (len(stars) - selected)), packed
                banks, hosts = linear_banks(stars)
                (_, exteriors, _), _ = fitted_matching(banks, hosts, 'one bank')
                baselines['older one-bank match'] = priced_outputs(wire, exteriors)
                assert baselines['older one-bank match'] == (0, 0)
            else:
                try:
                    local_geometry(rows)
                except ValueError as exc:
                    assert 'different rows' in str(exc)
                else:
                    raise AssertionError('the fallback must violate row-neighborhood separation')
                owners = fallback_owners(rows)
                assert len({p for p, _ in owners.values()}) == 2 and len(owners) == 60
                costs = [priced_outputs(wire, shared_draw(sites, owners, rng)) for _ in range(8)]
                assert costs == [(0, 0)] * 8
                baselines['shared right phases'] = costs
                corrupted = list(rows)
                p, a, b = corrupted[91]
                corrupted[91] = p, -a, -b
                try:
                    fallback_owners(corrupted)
                except ValueError:
                    pass
                else:
                    raise AssertionError('an inconsistent within-block phase passed the received test')
            baselines['constant'] = priced_outputs(wire, dict.fromkeys(sites, 0))
            baselines['signed fork'] = incumbent(wire)
            assert baselines['signed fork'] == ('odd literal triples', (0, 0))
            print(path.name, digest, len(wire.rows), baselines, flush=True)
            readings.append(baselines)
        assert readings[0] == readings[1]


if __name__ == '__main__':
    print('Literal mixed differences', mixed_differences(),
          'conditional projection checks', source_variance(),
          'shared-star seed evaluations', enumerate_shared_star(), flush=True)
    registered_bounds()
    with TemporaryDirectory() as tmp:
        native(Path(tmp))
