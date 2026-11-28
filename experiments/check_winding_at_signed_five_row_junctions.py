"""Literal cold controls for the signed ternary winding criterion and exact sampler."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from check_sat_loss_at_five_row_junctions import print_native
from perfect_fano_winding import coherent_endpoint_counts, correction_weights, half_words
from thermal_fano_released_ports import ternary_products
from winding_at_signed_five_row_junctions import (
    BITS, COLD, TRIPLES, WindingJunctions, complement_counts, corner_table,
    difference_weights, floor_log2, helper_weights, odds_interval, signed_groups, thermal_table,
)


def clause(scope, corner):
    return tuple(-v if bit else v for v, bit in zip(scope, corner))


def local_criteria():
    results = []
    for dec in (False, True):
        hs = thermal_table(dec)
        q = hs[0]*hs[3]/(hs[1]*hs[2])
        assert q*3 < 1
        assert all(COLD <= b/a <= 1/COLD for a, b in zip(hs, hs[1:]))
        accepted = Counter()
        for mask in range(1, 256):
            counts = Counter(x for i, x in enumerate(TRIPLES) if mask >> i & 1)
            p = ternary_products(corner_table(counts, hs))
            n = complement_counts(counts)
            assert all(p[i]/p[0] == q**(k-n[0]) for i, k in enumerate(n))
            ok = 2*max(p) <= sum(p)
            assert ok == (n.count(min(n)) >= 2)
            accepted[mask.bit_count()] += ok
        excluded = [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
        bad = [clause((1, 2, 3), corner) for corner in excluded]
        try:
            WindingJunctions(bad, dec)
        except ValueError as exc:
            assert 'complementary product' in str(exc)
        else:
            raise AssertionError("a unique smallest class passed")
        for v in (1, 2, 3):
            for b in BITS:
                law = WindingJunctions(bad, dec, {v: b})
                assert len(law.boundary.sites) == 2
        excess = floor_log2(1/(3*q))
        assert excess == 251
        results.append((sum(accepted.values()), excess))
    return results


def ladder(k, far):
    # The first 2k source names are cyclic rail edges, the last k are rungs.
    clauses, scopes = [], []
    for i in range(2*k):
        scope = ((i-1) % (2*k)+1, i+1, 2*k+i%k+1)
        scopes.append(scope)
        preferred = int(far and i >= k)
        for corner in TRIPLES:
            if corner[2] != preferred or corner[:2] == (1, 1):
                clauses.append(clause(scope, corner))
    return clauses, scopes


def local_tables(rows, dec, t):
    hs = thermal_table(dec, t)
    return {scope: corner_table(counts, hs) for scope, counts in signed_groups(rows).items()}


def raw_weight(tables, word):
    return prod(table[tuple(word[v] for v in scope)] for scope, table in tables.items())


def ladder_transfer(k, tables, scopes, pins=None):
    """Integer four-state strip with the crossed closing pair, including every rung."""
    pins = pins or {}
    matrices = []
    scale = F(1)
    for j in range(k):
        first, second = scopes[j], scopes[j+k]
        def evaluate(scope, ab, h):
            values = dict(zip(scope, (*ab, h)))
            if any(values[v] != b for v, b in pins.items() if v in values):
                return 0
            ordered = tuple(sorted(scope))
            return tables[ordered][tuple(values[v] for v in ordered)]
        entries = [sum(evaluate(first, (a, c), h)*evaluate(second, (b, d), h) for h in BITS)
                   for a, b, c, d in product(BITS, repeat=4)]
        # Every entry is dyadic and the scalar is common to the whole matrix.
        denom = max(F(w).denominator for w in entries)
        matrices.append([int(w*denom) for w in entries])
        scale /= denom
    total = 0
    for a, b in product(BITS, repeat=2):
        state = [int(v == 2*a+b) for v in range(4)]
        for matrix in matrices:
            state = [sum(state[i]*matrix[4*i+j] for i in range(4)) for j in range(4)]
        total += state[2*b+a]
    return scale*total


def conditional_atom(rows, sources, full, dec, t):
    # Read the actual retained/private names from the printer order. Multiply
    # the implemented conditional kernels and independently score literal rows.
    anchor, last, blocks = print_native(rows, dec)
    assert set(full) == set(sources) | set(range(anchor, last+1))
    cursor = anchor
    mass = F(1, 2)
    hs = thermal_table(dec, t)
    numerator, denominator = 0, F(1)
    for row, block in zip(rows, blocks):
        truth = tuple(sources[abs(v)] ^ (v < 0) for v in row)
        v = full[anchor]
        local = F(1)
        diffs = []
        for bit in truth:
            nxt, r, z = (full[cursor+i] for i in (1, 2, 3))
            cursor += 3
            d = v ^ nxt
            diffs.append(d)
            choices = helper_weights(bit, d, t)
            local *= choices[2*r+z]/sum(choices)
            if dec:
                cursor += 1
                weights = [t**(v == nxt == y) for y in BITS]
                local *= weights[full[cursor]]/sum(weights)
            v = nxt
        cursor += 1
        weights = difference_weights(truth, t, dec)
        mass *= local*weights[TRIPLES.index(tuple(diffs))]/(2*sum(weights))
        loss = direct_loss(block, full)
        numerator += loss
        denominator *= 2*hs[sum(truth)]
    assert cursor == last
    assert mass == t**numerator/(2*denominator)
    return numerator


def ladder_controls():
    rng = Random(173)
    checks = draws = certified = 0
    irreducible = []
    full_scores = []
    for dec in (False, True):
        hs = thermal_table(dec)
        # Multiplication by the rung unary preserves the original cubic log contrast.
        assert hs[0]*hs[2]**3 != hs[1]**3*hs[3]
        for far in (False, True):
            rows, scopes = ladder(3, far)
            graph = nx.Graph()
            for i in range(6):
                graph.add_edge(i, (i+1)%6)
                graph.add_edge(i, (i+3)%6)
            assert not nx.check_planarity(graph)[0]
            model = WindingJunctions(rows, dec)
            tables = local_tables(rows, dec, COLD)
            masses = []
            best = len(rows)
            for mask in range(512):
                word = {v+1: (mask >> v) & 1 for v in range(9)}
                actual = raw_weight(tables, word)
                expected = model.scale*model.boundary.weight(model.boundary.coherent_mask(mask))
                assert actual == expected
                best = min(best, direct_loss(rows, word))
                masses.append(actual)
                checks += 1
            assert best == (3 if far else 0) and (not far or 32*best > 3*len(rows))
            assert sum(masses) == ladder_transfer(3, tables, scopes)
            full_scores.append((dec, far, 3, len(rows)+1+floor_log2(sum(masses))))
            assert model.relative_partition(F(1, 10), F(1, 20)) == (1 << (len(rows)+1))*sum(masses)
            full = model.sample_exact(rng)
            conditional_atom(rows, {v: full[v] for v in model.names}, full, dec, COLD)
            draws += 1
            for k in (5, 8):
                extra, layout = ladder(k, far)
                ts = local_tables(extra, dec, COLD)
                full_scores.append((dec, far, k, len(extra)+1+floor_log2(ladder_transfer(k, ts, layout))))
                values = {v: 0 for v in range(2, 3*k+1, 2)}
                live = WindingJunctions(extra, dec, values)
                z = ladder_transfer(k, ts, layout, values)
                if len(live.boundary.sites) <= 10:
                    assert live.relative_partition(F(1, 8), F(1, 8)) == z*(1 << (len(extra)+1))
                    full = live.sample_exact(rng)
                    conditional_atom(extra, {v: full[v] for v in live.names}, full, dec, COLD)
                    draws += 1
                else:
                    # Test an actual nonplanar law beyond the enumeration branch,
                    # with a certified but conservatively long winding schedule.
                    _, steps, _, width = live.boundary.schedule(F(1, 8))
                    assert steps > 0 and width >= len(live.boundary.sites)
                    certified += 1
                irreducible.append((k, len(live.boundary.sites), floor_log2(z)))
    for dec in (False, True):
        for k in (3, 5, 8):
            scores = [v for d, _, size, v in full_scores if d == dec and size == k]
            assert scores[0]-scores[1]-1 > 18*(10*k)
    return checks, draws, certified, irreducible, full_scores


def flow_controls():
    rng = Random(922)
    rows = [(1, -2, 3), (1, 2, -3), (-1, 4, 5), (-4, 5, 6)]
    law = WindingJunctions(rows, True, {5: 0, 6: 1}, t=F(1, 2))
    half = law.boundary
    states = list(half_words(half))
    weights = {x: half.weight(x) for x in states}
    coords = range(2*len(half.sites))
    flows = transports = 0
    z0 = sum(w for x, w in weights.items() if not half.defects(x))
    z2 = sum(weights.values())-z0
    assert z2 <= comb(len(half.sites), 2)*(1 << (2*law.flip_bits))*z0
    for x in states:
        for i, j in combinations(coords, 2):
            y = x ^ (1 << i) ^ (1 << j)
            if y in weights:
                assert weights[x]*half.acceptance(x, y) == weights[y]*half.acceptance(y, x)
                flows += 1
        diff = [i for i in range(len(half.sites)) if parity_pair(x, i)]
        if diff:
            y = x ^ sum(1 << (2*i+1) for i in diff)
            assert not half.defects(y) and weights[x] <= (1 << (2*law.flip_bits))*weights[y]
            transports += 1
    for _ in range(200):
        x = rng.choice(states)
        assert half.step(x, 12, rng) in weights
    # A small actual pinned endpoint distribution with both branches of the
    # finite-grid correction having nonzero probability.
    tiny = WindingJunctions(rows, True, {3: 0, 4: 0, 5: 0, 6: 1}, t=F(1, 2)).boundary
    end = coherent_endpoint_counts(tiny, 160, 9)
    repair = correction_weights(tiny, end, 4)
    targets = [tiny.weight(tiny.coherent_mask(x)) for x in range(4)]
    for observed, residual, target in zip(end, repair, targets):
        assert F(15, 16)*F(observed, sum(end))+F(1, 16)*F(residual, sum(repair)) == target/sum(targets)
    return flows, transports, len(end)


def parity_pair(x, i):
    return ((x >> (2*i)) ^ (x >> (2*i+1))) & 1


def growing_fields(t, repetitions):
    # Each group has 4R unary-generating clauses and one genuine ternary factor.
    # At the shared spin the two large signed fields cancel on every coherent word.
    hs = thermal_table(False, t)
    records = []
    for repeat in repetitions:
        rows = [(1, 2, 3), (-1, 4, 5)]
        for scope, value in (((1, 2, 3), 0), ((1, 4, 5), 1)):
            rows += [clause(scope, (value, a, b)) for a, b in product(BITS, repeat=2)]*repeat
        tables = local_tables(rows, False, t)
        raw = max(max(hi, 1/lo) for scope, table in tables.items()
                  for lo, hi in [odds_interval(table, scope.index(1))])
        model = WindingJunctions(rows, t=t)
        constant = (hs[0]*hs[1]**3*hs[2]**3*hs[3])**repeat
        for x in range(32):
            word = {i: x >> (i-1) & 1 for i in range(1, 6)}
            truth1 = sum(word[i] for i in (1, 2, 3))
            truth2 = 1-word[1]+word[4]+word[5]
            correct = constant*hs[truth1]*hs[truth2]
            assert raw_weight(tables, word) == correct
            assert model.scale*model.boundary.weight(model.boundary.coherent_mask(x)) == correct
        records.append((repeat, floor_log2(raw), model.flip_bits))
    assert records[-1][1] > records[0][1]+60
    assert max(k for _, _, k in records) <= (256 if t == COLD else 6)
    return records


if __name__ == '__main__':
    print('Admissible nonempty corner sets and failed log-odds floor:', local_criteria(), flush=True)
    print('Native flows, injective repairs and exact corrected endpoints:', flow_controls(), flush=True)
    print('Warm raw and balanced bit bounds:', growing_fields(F(1, 2), (1, 4, 16, 64)), flush=True)
    print('Cold raw and balanced bit bounds:', growing_fields(COLD, (1, 4, 12)), flush=True)
    print('Source weights, full draws, larger schedules, pinned and full log floors:', ladder_controls())
