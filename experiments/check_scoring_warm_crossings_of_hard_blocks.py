"""Rational activity, transfer and literal full-partition checks for a positive crossing round."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from check_physical_gate_graph import body_fixture
from check_warm_tables_across_hard_parity_blocks import fixture_tables
from deterministic_matching_tilt_scores import components, subsets
from disjoint_xor_parity_blocks import host_bound
from known_parent_xor_gas import BITS, chart_factors
from scoring_warm_crossings_of_hard_blocks import CrossingHost, WarmCrossingScores, conditioned_gas
from warm_tables_across_hard_parity_blocks import HardRoundPath, from_hard_crossing_clauses


def rate_certificate():
    zone = F(120, 2**96)+F(1008, 700*1024)
    physical = host_bound(1)+6*zone+F(6, 63)
    logical = 9*zone+F(7, 63)
    assert max(physical, logical) < F(1, 8)
    reads = [{0, 1, 2}, {0}, {0}, {1}, {1}, {2}, {2}]
    host = CrossingHost([set()]*3, [F(1, 4096)]*3, [{0}, {1}, {2}], reads)
    assert len(host.ports[3]) == 9
    assert F(56, 57) < host.minimum_eta() < F(63, 64)
    return float(physical), float(logical), host.minimum_eta()


def exact_gas(gas):
    return sum(prod(gas.activity(c) for c in components(support, gas.ports))
               for support in subsets(gas.host))


def component_caps():
    # Sites 0 and 2 read the same block but are disconnected in the original physical graph.
    physical_ports = [{1}, {0}, set()]
    rates = (F(1, 2048), F(1, 4096), F(1, 2048))
    host = CrossingHost(physical_ports, rates, [{0}, {1}, {0}], [{0, 1}])
    tests = ((5, {0, 5}),)
    def weight(c, word):
        if {0, 1} <= c:
            return F(0)
        return prod(rates[v]/(1+((word >> (2 if v == 1 else 0)) & 1)) for v in c)
    checked = 0
    for a, b, t in product(((1, 2), (1,), (2,)), ((0, 4), (0,), (4,)), (F(1, 99), F(1, 63))):
        domains = a, b
        weights = tuple(tuple(F(1, 3)**w.bit_count() for w in d) for d in domains)
        gas = conditioned_gas(host, domains, (3, 4), weights, tests, t, weight, None)
        assert gas.activity({0, 2}) > 0 and gas.activity({0, 1}) == 0
        direct = F(0)
        for u, v in product(a, b):
            word = u | v
            physical = sum(prod(weight(c, word) for c in components(support, physical_ports))
                           for support in subsets({0, 1, 2}))
            direct += F(1, 3)**word.bit_count()*physical*(1+t*((word & 5) in tests[0][1]))
        assert exact_gas(gas) == direct/prod(map(sum, weights))
        checked += 1
    return checked


def tied_cycles():
    counts = segments = insertions = 0
    for n, eta in product((3, 4, 6, 8, 16, 32, 64, 256), (F(63, 64), F(99, 100))):
        t = (1-eta)/eta
        masks = tuple(3 << (2*i) for i in range(n))
        domains = tuple((1 << (2*i), 2 << (2*i)) for i in range(n))
        edges = [(i, (i+1) % n) for i in range(n)]
        tests = []
        for i, j in edges:
            mask = (2 << (2*i)) | (1 << (2*j))
            tests.append((mask, {0, mask}))
        host = CrossingHost((), (), (), [set(e) for e in edges])
        gas = conditioned_gas(host, domains, masks, ((1, 1),)*n, tests, t, None, None)
        for start in {0, n//2, n-1}:
            for length in range(1, min(n-1, 5)+1):
                support = {(start+i) % n for i in range(length)}
                assert gas.activity(support) == (t/2)**length
                segments += 1
        # Two orientations per hard minimum. Equality across the marked edge prefers reversal.
        same, flipped = F(1), F(0)
        for _ in range(n):
            same, flipped = (eta*same+flipped)/2, (same+eta*flipped)/2
        expected = 2*same
        assert expected == ((1+eta)/2)**n+((eta-1)/2)**n
        if n <= 8:
            assert gas.activity(gas.host) == (t/2)**n*(1+(-1)**n)
            assert exact_gas(gas)*eta**n == expected
            lo, hi = F(1), F(1)
            for _, _, left, right in chart_factors(gas, F(1, 128*n)):
                lo *= left
                hi *= right
            assert eta**n*lo <= expected <= eta**n*hi <= eta**n*lo*F(65, 64)
            insertions += 1
        counts += 1
    return counts, segments, insertions


def printed_neighborhoods():
    edges = [(i, i+1) for i in range(4) for _ in range(24)]
    rows, _, parents = body_fixture(5, edges, None, 1, 1, 13843)
    hard, crossing = fixture_tables([tuple(reversed(parents[i:i+2])) for i in range(4)])
    path = from_hard_crossing_clauses(rows, 2, 31, hard, crossing, F(99, 100), {parents[0]: 1})
    stage = path.individual(0)
    block_at = {i: h for h, scope in enumerate(path.blocks) for i in scope}
    read = [set(block_at[i] for i in group if i < 4) for group in stage.at]
    logical = [{block_at[i] for i in range(4) if (mask >> i) & 1} for mask, _ in path.rounds.tables]
    cliques = [set().union(*(stage.zones[i] for i in scope)) for scope in path.blocks]
    selectors = stage.base.n
    counts = 0
    for v, scopes in enumerate(read+logical):
        assert len(scopes) <= (2 if v < len(read) else 3)
        physical = set().union(*(cliques[h] for h in scopes))
        marks = sum(bool(scopes & scope) for scope in logical)
        if v < len(read):
            physical.update(stage.port(v) | {v})
            sel_cap, spa_cap, mark_cap = 1204+6*120, 10089+6*1008, 6
        else:
            sel_cap, spa_cap, mark_cap = 9*120, 9*1008, 7
        sel = sum(u < selectors for u in physical)
        assert sel <= sel_cap and len(physical)-sel <= spa_cap and marks <= mark_cap
        counts += 1
    return len(rows), counts


def physical_scores(rng):
    body, rows = physical_fixture()
    raw = literal_masses(body, rows)
    edges = [(i, i+1) for i in range(4)]
    hard, crossing = fixture_tables(edges)
    eps = F(1, 16)
    intervals = atoms = covariances = 0
    for eta in (F(19, 20), F(63, 64), F(99, 100), F(1)):
        path = HardRoundPath(body, hard, crossing, eta, 2)
        scorer = WarmCrossingScores(path)
        supported = {sum(option) for option in product(*scorer.domains(None))}
        weights = {w: raw[w]*eta**path.rounds.failures(w) for w in supported}
        for values in product((None, 0, 1), repeat=4):
            pins = {i: v for i, v in enumerate(values) if v is not None}
            actual = sum(weight for word, weight in weights.items()
                         if all((word >> i) & 1 == v for i, v in pins.items()))
            lo, hi = scorer.count_interval(eps, pins)
            assert lo <= actual <= hi <= (1+eps)*lo
            intervals += 1
        if eta == F(99, 100):
            for b in BITS:
                _, gas = scorer.chart(b, scorer.domains(None))
                index = scorer.host.physical_count
                mark = gas.activity({index})
                mixed = gas.activity({3, index})
                assert mixed != gas.activity({3})*mark
                covariances += 1
            for pins in ({}, {0: 0}, {2: 1, 1: 0}, {0: 0, 2: 0}):
                good = {w: v for w, v in weights.items() if all(w >> i & 1 == b for i, b in pins.items())}
                lo, hi = scorer.pin_probability(pins, eps)
                assert lo <= F(sum(good.values()), sum(weights.values())) <= hi <= (1+eps)*lo
                if not good:
                    continue
                bits, colors = path.prepare_sampler(pins)(rng)
                work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
                z = sum((work[2*i][0] ^ work[2*i+1][0]) << i for i in range(4))
                h = tuple(bits[v] for v in body.parent_ids)
                completion = (bits[body.selector_ids[0]],), work, colors
                literal = literal_weight(rows, body.stage.base, bits, colors)*eta**path.rounds.failures(z)
                lo, hi = scorer.atom_probability(h, completion, eps, pins)
                assert lo <= F(literal, sum(good.values())) <= hi <= (1+eps)*lo
                assert scorer.atom_probability(h, completion, eps, {0: 1-(z & 1)}) == (0, 0)
                atoms += 1
    eta = F(99, 100)
    for tables, power in (([], 0), ([((edges[0],), [])], 1),
                          ([((edges[0],), [(0,), (1,)])], 0)):
        scorer = WarmCrossingScores(HardRoundPath(body, hard, tables, eta, 2))
        assert not scorer.predicates and scorer.constant == eta**power
        lo, hi = scorer.count_interval(eps)
        assert lo <= eta**power*sum(raw[z] for z in supported) <= hi <= (1+eps)*lo
        intervals += 1
    return intervals, covariances, atoms


if __name__ == "__main__":
    print("Original neighborhood bounds and seven-table example threshold", rate_certificate(), flush=True)
    print("Independently summed old-component cap cases", component_caps(), flush=True)
    print("Tied-cycle partitions, marked segments and insertion products", tied_cycles(), flush=True)
    print("Relabeled 24-copy private rows and augmented neighborhoods", printed_neighborhoods(), flush=True)
    print("Named physical clamp intervals, mixed covariances and atoms", physical_scores(Random(262110)), flush=True)
