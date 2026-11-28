"""Cold complemented-product separation, native lifts, and chart/terminal controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_winding_at_signed_five_row_junctions import conditional_atom, ladder_transfer, local_tables
from correlated_bond_information import log_bounds
from thermal_fano_released_ports import ternary_products
from winding_at_signed_five_row_junctions import odds_interval
from three_forbidden_corners_at_native_junctions import (
    BITS, COLD, CORNERS, TRIPLES, MarkedLadder, complement, corner_table, deficit,
    filled_winding_table, normalized, thermal_table,
)


def winding(table):
    values = ternary_products(table)
    return 2*max(values) <= sum(values)


def local_tests():
    rng = Random(581)
    measurements = []
    pins = 0
    for dec in (False, True):
        hs = thermal_table(dec)
        f = corner_table(Counter(CORNERS), hs)
        p = normalized(f)
        g = deficit(p)
        assert g > F(1, 90)
        q = filled_winding_table(p)
        assert winding(q) and deficit(q) == 0
        cost = sum(p[x]**2/q[x] for x in TRIPLES)
        assert 1/(1-F(1, 8100)) < cost < F(11, 10)
        first = corner_table(Counter(CORNERS[:2]), hs)
        last = corner_table(Counter(CORNERS[2:]), hs)
        assert winding(first) and winding(last)
        # Reporting all three parallel internal edges produces the forbidden law exactly.
        assert all(first[x]*last[x] == f[x] for x in TRIPLES) and not winding(f)
        for _ in range(128):
            test = normalized({x: F(rng.randrange(1, 100)) for x in TRIPLES})
            tv = sum(abs(p[x]-test[x]) for x in TRIPLES)/2
            assert abs(g-deficit(test)) <= tv
        fields = [(hs[k], hs[k+1]) for k in range(3)]
        fields += [tuple(reversed(pair)) for pair in fields]
        for env in product(fields, repeat=3):
            unary = [[v/max(pair) for v in pair] for pair in env]
            z = sum(p[x]*prod(u[b] for u, b in zip(unary, x)) for x in TRIPLES)
            actual = normalized({x: p[x]*prod(u[b] for u, b in zip(unary, x)) for x in TRIPLES})
            assert deficit(actual) == g*prod(prod(u) for u in unary)/z**2
            assert deficit(actual) > COLD**3/90
            pins += 1
        measurements.append(((10**7*g).__floor__(), (10**7*cost).__floor__()))
    assert [x[0] for x in measurements] == [136324, 111194]
    # In the natural-log edit bound, ln((3/2)e 2^22) < 17.
    assert 1+log_bounds(F(3, 2))[1]+22*log_bounds(2)[1] < 17
    assert F(1, 81000)-F(34, 1 << 22) > F(1, 250000)
    return measurements, pins


def terminal_controls():
    rng = Random(562)
    checked = 0
    for _ in range(100):
        hs = thermal_table(bool(rng.randrange(2)), F(1, 2))
        corners = rng.sample(TRIPLES, 2)
        first, second = (corner_table(Counter([c]), hs) for c in corners)
        assert winding(first) and winding(second)
        # One hidden join z; w is either pinned or summed as a fourth terminal.
        for w_values in ((0,), (1,), BITS):
            law = {(a, b, c): sum(first[a, b, z]*second[z, c, w]
                                   for z in BITS for w in w_values) for a, b, c in TRIPLES}
            assert winding(law)
            checked += 1
    return checked


def native_controls():
    rng = Random(89)
    results, draws, direct = [], 0, 0
    for k in (4, 6, 10):
        for far in (False, True):
            example = MarkedLadder(k, far)
            s, m = len(example.rows), len(example.marked)
            assert s == 8*k-m and 32*(k-m) > 3*s
            zero = {v: 0 for v in range(1, 3*k+1)}
            minimum = k-m if far else 0
            assert direct_loss(example.rows, zero) == minimum
            if k == 4:
                costs = []
                for x in range(1 << (3*k)):
                    bits = {j: x >> (j-1) & 1 for j in zero}
                    costs.append(direct_loss(example.rows, bits))
                assert min(costs) == minimum
                direct += len(costs)
            for dec in (False, True):
                law = example.independent_law(dec)
                tables = local_tables(example.rows, dec, COLD)
                transfer = ladder_transfer(k, tables, example.layout)
                assert transfer == law.source_partition
                ratio = law.single_moment**m
                # Exact one-chart cost on the full native law with the same conditional completion.
                assert ratio > (1-F(1, 8100))**(-m)
                for repair in (False, True):
                    full = law.native_draw(repair, rng)
                    source = {j: full[j] for j in zero}
                    conditional_atom(example.rows, source, full, dec, COLD)
                    # Independently compare both normalized source laws at the drawn word.
                    raw = prod(tbl[tuple(source[v] for v in scope)] for scope, tbl in tables.items())
                    assigned = [tuple(source[v] for v in example.layout[i]) for i in example.marked]
                    outside = prod(F(weights[source[v]])/sum(weights) for v, weights in law.unary.items())
                    assert raw/transfer == outside*prod(law.local[x] for x in assigned)
                    qword = outside*prod(law.windable[x] for x in assigned)
                    assert qword > 0
                    draws += 1
                results.append((k, far, dec, minimum, (10**6*ratio).__floor__()))
    return direct, draws, results


def interacting_controls():
    from networkx import Graph
    from networkx.algorithms.bipartite import maximum_matching

    verified = odds_checks = guards = good_tables = 0
    for far in (False, True):
        model = MarkedLadder(32, far, interacting=True)
        v = 2*model.k
        marked = {edge for i in model.marked for edge in model.layout[i]}
        assert len(model.marked) == 2 and len(marked) == 3*len(model.marked)
        assert len(model.rows) == 5*v-2*len(model.marked)
        loss = direct_loss(model.rows, {j: 0 for j in range(1, 3*model.k+1)})
        assert loss == (model.k-len(model.marked) if far else 0)
        assert not far or 32*loss > 3*len(model.rows)
        guard_graph, neighbors = Graph(), set()
        for i, scope in enumerate(model.layout):
            if i in model.marked:
                continue
            shared = set(scope) & marked
            assert len(shared) <= 1
            if shared:
                neighbors.add(('site', i))
                for edge in set(scope)-marked:
                    guard_graph.add_edge(('site', i), ('edge', edge))
        pairs = maximum_matching(guard_graph, neighbors)
        assert len(neighbors) == 3*len(model.marked)
        assert len({pairs[n] for n in neighbors}) == len(neighbors)
        guards += len(neighbors)
        for dec in (False, True):
            hs = thermal_table(dec)
            p = normalized(corner_table(Counter(CORNERS), hs))
            assert all(b >= 2*a for a, b in zip(hs, hs[1:]))
            for odds in product((hs[1]/hs[2], hs[2]/hs[3]), repeat=3):
                cond = normalized({x: w*prod(r if b else 1 for r, b in zip(odds, x))
                                   for x, w in p.items()})
                assert deficit(cond) > F(1, 26)
                good_tables += 1
            # Check the true cold odds before erasing the cancelling opposed fields.
            tables = [corner_table(c, hs) for c in model.factors]
            max_odds = {edge: F(1) for edge in model.fields}
            for scope, table in zip(model.layout, tables):
                for j, edge in enumerate(scope):
                    if edge in max_odds:
                        max_odds[edge] *= odds_interval(table, j)[1]
            assert all(odds <= F(1, 4) for odds in max_odds.values())
            odds_checks += len(max_odds)
            # Independently sum complete marked triples under fixed exteriors.
            # The warmer 1/64 law keeps the finite shape check inexpensive.
            warm = thermal_table(dec, F(1, 64))
            tables = [corner_table(c, warm) for c in model.factors]
            rng = Random(189)
            for _ in range(2):
                outside = {j: rng.randrange(2) for j in range(1, 3*model.k+1) if j not in marked}
                law = {}
                for assigned in product(BITS, repeat=len(marked)):
                    w = outside | dict(zip(sorted(marked), assigned))
                    key = tuple(tuple(w[edge] for edge in model.layout[i]) for i in model.marked)
                    law[key] = prod(t[tuple(w[edge] for edge in scope)] for t, scope in zip(tables, model.layout))
                law = normalized(law)
                marginals = [{x: sum(mass for key, mass in law.items() if key[i] == x) for x in TRIPLES}
                             for i in range(len(model.marked))]
                assert all(deficit(q) > 0 for q in marginals)
                for key, prob in law.items():
                    assert prob == prod(q[x] for q, x in zip(marginals, key))
                    verified += 1
    assert F(4, 5)**3/26**2 == F(16, 21125)
    return verified, odds_checks, guards, good_tables

if __name__ == '__main__':
    print('Scaled local deficits and actual chart costs, exterior fields:', local_tests(), flush=True)
    print('Windable hidden-terminal contractions:', terminal_controls(), flush=True)
    print('Genuinely interacting exterior-conditional atoms:', interacting_controls(), flush=True)
    print('Enumerated source losses, complete native draws and full moments:', native_controls())
