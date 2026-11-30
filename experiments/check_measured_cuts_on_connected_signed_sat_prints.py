"""Weighted-ball certificates, genuine connected chart support and literal native witnesses."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import marked_counts, numbered_rows, old_chain, path_charts, path_inventory
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from measured_cuts_on_the_numbered_folded_sat_quotient import fit_measured_cuts, light_ball, numbered_cut_word
from repeated_star_parities_in_the_signed_socket_lift import sizing


def primal(scopes):
    graph = nx.Graph()
    for scope in scopes:
        graph.add_edges_from(combinations(scope, 2))
    return graph


def connected_sources():
    result = []
    for k in (2, 5, 16, 64):
        old = old_chain(k)
        assert len(set(old)) == len(old) == 5*k
        assert set(Counter(abs(v) for row in old for v in row).values()) == {5}
        assert all(len(set(map(abs, row))) == 3 and any(v > 0 for v in row) for row in old)
        assert nx.is_connected(primal(tuple(tuple(map(abs, row)) for row in old)))
        scopes = [set(map(abs, row)) for row in path_charts(k)]
        assert len({frozenset(q) for q in scopes}) == 2*k-1
        assert all(a & b for a, b in zip(scopes, scopes[1:]))
        counts = marked_counts(path_inventory(k, 1, opposed=False), 450)
        graph = primal(counts)
        assert nx.is_biconnected(graph) and len(graph) == 30*(2*k-1)
        result.append((k, len(old), len(graph)))
    return result


def small_certificates():
    rng = Random(82346)
    cases = assignments = 0
    for n in range(5, 13):
        possible = list(combinations(range(n), 4))
        for j in range(12):
            counts = {q: Counter({0: rng.randrange(1, 9), 1: rng.randrange(1, 9)})
                      for q in rng.sample(possible, min(len(possible), 2*n))}
            weights = {s: w.total() for s, w in counts.items()}
            graph = primal(counts)
            degrees = {v: sum(w for s,w in weights.items() if v in s) for v in graph}
            root = min(graph, key=lambda v: (-degrees[v], v))
            cap = rng.randrange(1, n+1)
            got, _ = light_ball(weights, cap)
            balls = []
            for radius in range(n):
                ball = nx.single_source_shortest_path_length(graph, root, radius).keys()
                if len(ball) > cap:
                    break
                crossing = [s for s in weights if any(v in ball for v in s) and any(v not in ball for v in s)]
                shell = set(nx.single_source_shortest_path_length(graph, root, radius+1)) - ball
                charge = sum(weights[s] for s in crossing)
                assert charge <= sum(degrees[v] for v in shell)
                balls.append((Fraction(charge, sum(degrees[v] for v in ball)), -len(ball), set(ball)))
            assert got == min(balls, key=lambda b: b[:2])[2]
            fit = fit_measured_cuts(counts, cap, excluded={0} if j % 3 == 0 else ())
            masks = [(sum(1 << v for v in s), w) for s,w in counts.items()]
            def score(word):
                return sum(w[1 ^ ((word & mask).bit_count() % 2)] for mask,w in masks)
            best = min(map(score, range(1 << n)))
            seen = score(sum(value << v for v, value in fit.word.items()))
            assert fit.internal_loss <= best <= seen == fit.measured_loss <= fit.certificate
            assert seen <= fit.fixed_loss + fit.mobile_weight//2
            assert seen-best <= fit.cut_weight + fit.excluded_weight
            cases += 1
            assignments += 1 << n
    return cases, assignments


def bank_inequality():
    ratios = []
    for i, j in product(range(16), repeat=2):
        errors = i*j + (15-i)*(15-j)
        for a, b in product(range(i+1), range(j+1)):
            actual = min(a, b) + min(i-a, j-b)
            assert 137*actual <= 11*errors
        if errors:
            ratios.append((Fraction(225*min(i, j), errors), i, j))
    assert max(ratios) == (Fraction(2475, 137), 11, 11)
    return 256, sum((i+1)*(j+1) for i,j in product(range(16), repeat=2))


def literal_frame_costs(inventory, copies, word):
    total = [0, 0]
    literal = 0
    for frame, times in inventory:
        rows = ordinary_rows(((0, frame),))
        for flip in (0, 1):
            bits = {abs(lit): word.get(abs(lit), 0) ^ flip for lit in frame}
            raw = optimal_word(rows, bits)
            cost = loss(rows, raw)
            for decorated in (False, True):
                _, _, blocks = print_native(rows, decorated)
                native = [row for block in blocks for row in block]
                assert loss(native, lift_named_word(rows, raw, decorated)) == cost
                literal += len(native)
            total[flip] += copies*times*cost
    return tuple(total), literal


def cyclic_packets():
    output = []
    for k, expected in ((4, (10, 990, 13)), (8, (18, 1830, 26)), (16, (34, 2280, 28))):
        inventory = path_inventory(k, 4096, seed=7411)
        base = sum(n for _,n in inventory)
        unit = lcm(DEGREE, 225)
        scale = max((base+1)**4, 225*(1 << 40))
        full = ((scale + unit - 1)//unit)*unit
        for copies in (450, full):
            P = base*copies
            counts = marked_counts(inventory, copies)
            names = max(map(len, nx.biconnected_components(primal(counts))))
            fit = fit_measured_cuts(counts, 3*(P.bit_length()-1))
            costs, literal = literal_frame_costs(inventory, copies, fit.word)
            toll, wrong, score = expected
            assert fit.internal_loss == fit.excluded_weight == 0
            assert fit.cut_weight == toll*copies and fit.measured_loss*225 == wrong*copies
            assert costs == (score*copies,)*2 and 16*max(costs) < 45*P
            assert 137*sum(costs) <= 11*225*fit.measured_loss
            if copies == full:
                assert copies % DEGREE == 0 and copies >= (base+1)**4
            output.append((k, copies, P, names, len(fit.pieces), fit.cut_weight,
                           fit.measured_loss, costs[0], literal))
    return output


def numbered_replay():
    inventory = path_inventory(2, 3, seed=7411)
    raw = numbered_rows(inventory, 4)
    counts = marked_counts(inventory, 4)
    assert max(map(len, nx.biconnected_components(primal(counts)))) == 50
    result = []
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [clause for block in blocks for clause in block]
        Random(2607).shuffle(printed)
        for enabled in (False, True):
            fit, costs, words = numbered_cut_word(printed, orient=enabled)
            assert fit.cut_weight == 38 and fit.internal_loss == 0 and len(fit.pieces) == 6
            assert (fit.measured_loss, costs) == ((2, (52, 52)) if enabled else (19, (152, 152)))
            assert tuple(loss(printed, w) for w in words) == costs
            assert (16*max(costs) < 45*48) == enabled
            result.append((len(printed), enabled, fit.measured_loss, costs))
    return result


def registered_packet_sizes():
    inventory = path_inventory(4, 4096, seed=7411)
    base = sum(n for _, n in inventory)
    signed_pools = len({lit for frame, _ in inventory for lit in frame})
    reference = marked_counts(inventory, 450)
    fit = fit_measured_cuts(reference, 3*((450*base).bit_length()-1))
    assert fit.measured_loss == 1980
    receipt = []
    for separated in (False, True):
        copies, girth, _ = sizing(base, signed_pools, separated=separated)
        counts = marked_counts(inventory, copies)
        errors = sum(w[1 ^ (sum(fit.word.get(v, 0) for v in scope) % 2)] for scope,w in counts.items())
        costs, literal = literal_frame_costs(inventory, copies, fit.word)
        assert costs == (13*copies,)*2
        receipt.append((copies.bit_length(), girth, copies % 225, 225*errors-990*copies, literal))
    assert receipt == [(683, 4, 150, -3375, 42240), (116376, 334, 0, 0, 42240)]
    return receipt


if __name__ == "__main__":
    print("Connected old sources and true chart support blocks", connected_sources(), flush=True)
    print("Measured cuts against exact optima", small_certificates(), flush=True)
    print("Full-bank charges and actual two-orientation splits", bank_inequality(), flush=True)
    print("Full cyclic packets, original-degree scales and private scores", cyclic_packets(), flush=True)
    print("Raw numbered replays", numbered_replay(), flush=True)
    print("Frozen four-core word at the registered ordinary and separated sizes", registered_packet_sizes())
