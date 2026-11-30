"""An independent structural and microscopic test of a minimum mixed service separator."""

from collections import Counter, defaultdict
from itertools import combinations
from math import prod
from random import Random

import networkx as nx
from sympy import Matrix, eye

from binary_low_services_on_numbered_sat import BinaryLowSource
from check_articulation_service_words_on_binary_low_sat import fork_holes, scope_rules
from check_binary_low_services_on_signed_sat_covers import literal_loss, make_rows
from check_matched_last_words_on_two_scope_socket_prints import BASE
from check_sat_loss_at_five_row_junctions import print_native
from constructing_regular_cuts_from_biased_planted_signs import positive_definite
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from independent_separating_parities_for_two_scope_sat import read_scopes
from matched_components_at_the_clause_cutoff import maximum_matching
from matching_certificates_on_bipartite_sat_service_blocks import (
    active_graph, shore_matching_word, shore_or_matching_word, terminal_paths,
)
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from separating_mixed_services_on_numbered_sat import (
    minimum_service_separator, separated_numbered_pair, separated_service_word, separator_or_matching_word,
)


def mixed_formula(neighbors, *, separate=False, both_forks=False, triple_count=None):
    """Only the fixture writer uses the old grouping, coloring and initial matching."""
    n = len(neighbors)
    matching, owner = maximum_matching(range(n), dict(enumerate(neighbors)))
    assert len(matching) == len(owner) == n
    edges = [(i, n+j) for i, row in enumerate(neighbors) for j in row]
    adjacent = defaultdict(list)
    for i, j in edges:
        adjacent[i].append(j)
        adjacent[j].append(i)
    if both_forks:
        triples = set()
    elif separate:
        used = set()
        triples = set()
        for j in range(n, 2*n):
            if used.isdisjoint(adjacent[j]):
                triples.add(j)
                used.update(adjacent[j])
    else:
        triples = set(range(n, n+(n//2 if triple_count is None else triple_count)))
    holes = {}
    for v in adjacent:
        if both_forks:
            holes[v] = fork_holes(0)
        elif v in triples:
            holes[v] = (0, 1, 7)
        else:
            singleton = v % 3 if v < n else adjacent[v].index(owner[v-n])
            holes[v] = fork_holes(singleton)
    return make_rows(scope_rules(edges, holes)), len(triples)


def ramanujan_samples():
    neighbors = BASE
    rng = Random(78401)
    yield neighbors
    for _ in range(3):
        n = len(neighbors)
        for _trial in range(1000):
            signed = Matrix.zeros(n)
            for i, row in enumerate(neighbors):
                for j in row:
                    signed[i, j] = 1 - 2*rng.randrange(2)
            if positive_definite((8*eye(n)-signed.T*signed).tolist()):
                break
        else:
            raise AssertionError("a small exact two-lift was not found")
        neighbors = tuple(tuple(j + n*(sheet ^ int(signed[i, j] == -1)) for j in row)
                          for sheet in (0, 1) for i, row in enumerate(neighbors))
        yield neighbors


def prices(rows, n, t):
    source = BinaryLowSource(Counter(rows))
    assert len(rows) == len(set(rows)) == 15*n
    assert all(len(set(map(abs, row))) == 3 for row in rows)
    incident = Counter(abs(v) for row in rows for v in row)
    assert len(incident) == 9*n and set(incident.values()) == {5}
    graph = active_graph(source)
    assert nx.is_biconnected(graph) and nx.is_bipartite(graph)
    assert len(source.ternary) == t and len(source.forks) == 2*n-t
    cert = terminal_paths(rows)
    assert len(cert.cut) == len(cert.paths) == t
    assert len({v for a, _, b in cert.paths for v in (a,b)}) == 2*t
    assert all(graph[a][b]["low"] == low for a, low, b in cert.paths)
    assert all(a in source.forks and b in source.ternary for a, _, b in cert.paths)
    residual = graph.copy()
    residual.remove_nodes_from(cert.cut)
    assert not set(residual) & set(source.ternary)
    word = shore_matching_word(rows)
    assert word is not None and literal_loss(rows, word) == 0
    safe = source.match({})
    assert literal_loss(rows, safe) == n - t
    fit = source.fit()
    if min(2**len(source.forks), 3**t) > len(source.lows)+1:
        assert fit.failed == n - t
    return cert, fit.failed


def normalized_safe_word(rows):
    counts = Counter(rows)
    totals, holes, _ = read_scopes(counts)
    switch = set()
    for low, total in totals.items():
        if total != 2:
            continue
        first, second = sorted(holes[low])
        for j, site in enumerate(low):
            if (first & second) & (1 << j):
                switch.add(site)
    aligned = Counter({tuple(-v if abs(v) in switch else v for v in row): m
                       for row, m in counts.items()})
    word = BinaryLowSource(aligned).match({})
    return {v: bit ^ (v in switch) for v, bit in word.items()}


def growth_checks():
    reports = []
    for neighbors in ramanujan_samples():
        n = len(neighbors)
        for separate in (False, True):
            rows, t = mixed_formula(neighbors, separate=separate)
            cert, cost = prices(rows, n, t)
            if separate:
                assert n <= 7*t and 3*t <= n and cert.disjoint_neighborhoods
            # Site permutations, independent old sign switches and clause shuffles preserve the certificate.
            rng = Random(619907+n+int(separate))
            sites = sorted({abs(v) for row in rows for v in row})
            relabel = {a: b*(1-2*rng.randrange(2)) for a,b in zip(sites, rng.sample(sites, len(sites)))}
            changed = [tuple(relabel[abs(v)]*(1 if v > 0 else -1) for v in row) for row in rows]
            rng.shuffle(changed)
            new = terminal_paths(changed)
            word = shore_matching_word(changed)
            assert len(new.paths) == t and word is not None and literal_loss(changed, word) == 0
            assert literal_loss(changed, normalized_safe_word(changed)) == n-t
            reports.append((n, t, cost, cert.disjoint_neighborhoods))
    return reports


def scope_spectrum():
    neighbors = BASE
    n = len(neighbors)
    rows, _ = mixed_formula(neighbors)
    source = BinaryLowSource(Counter(rows))
    old = Matrix([[len(set(a) & set(b)) for b in source.highs] for a in source.lows])
    assert set(old) == {0, 1} and all(sum(old.row(i)) == 3 for i in range(3*n))
    B = Matrix([[int(j in row) for j in range(n)] for row in neighbors])
    gram = old.T*old
    gram_core = (3*eye(n)).row_join(3*eye(n)).row_join(B)
    gram_core = gram_core.col_join(gram_core).col_join(B.T.row_join(B.T).row_join(3*eye(n)))
    assert gram.charpoly().all_coeffs() == gram_core.charpoly().all_coeffs()
    assert (B.T*B).eigenvals() == {9: 1, 4: 1, 2: 2, 1: 1, 0: 1}
    # Lift the quotient to the actual 2+3 repeated ordinary-clause incidence matrix.
    scopes = tuple(source.lows) + tuple(source.highs)
    clause_scopes = [tuple(sorted(map(abs, row))) for row in rows]
    sites = sorted({v for scope in scopes for v in scope})
    actual = Matrix([[int(v in scope) for v in sites] for scope in clause_scopes])
    lift = Matrix([[int(scope == parent) for parent in scopes] for scope in clause_scopes])
    size = len(source.lows)
    repeated = (6*eye(size)).row_join(3*old).col_join((2*old.T).row_join(9*eye(size)))
    assert actual*(actual.T*lift) == lift*repeated
    assert actual.rank() == Matrix([[int(v in s) for v in sites] for s in scopes]).rank()
    return old.shape, actual.shape


def price_all_parents(rows):
    """Price each retained subset of triple terminals directly from its fork neighbors."""
    source = BinaryLowSource(Counter(rows))
    graph = active_graph(source)
    options = {v: source.highs[v].maximal for v in graph}
    triples = set(source.ternary)
    separated = terminal_paths(rows).disjoint_neighborhoods
    assert all(set(graph[v]) <= set(source.forks) for v in triples)
    products = []
    for root in (None, *graph):
        remaining = sorted(triples - {root})
        upper = 3**len(remaining)
        for k in range(1, len(remaining) + 1):
            for kept in combinations(remaining, k):
                neighbors = {w for v in kept for w in graph[v]} - {root}
                upper = min(upper, 3**(len(remaining)-k) * 2**len(neighbors))
        for mask in (options[root] if root is not None else (None,)):
            local = dict(options)
            if root is not None:
                local[root] = (mask,)
            cut = minimum_service_separator(source.ends, local)
            assert prod(len(local[v]) for v in cut) == upper
            if separated:
                unit = minimum_service_separator(source.ends, local, unit=True)
                assert upper == 3**len(remaining) and len(unit) == len(remaining)
        products.append(upper)
    return products[0], min(products[1:]), max(products[1:])


def negative_controls():
    results = []
    for n, separate, count in ((6, False, 3), (6, False, 4), (12, False, 6), (24, True, None)):
        neighbors = next(b for b in ramanujan_samples() if len(b) == n)
        rows, t = mixed_formula(neighbors, separate=separate, triple_count=count)
        prices = price_all_parents(rows)
        try:
            perfect = separated_service_word(rows)
        except ValueError as exc:
            assert "separator enumeration exceeds" in str(exc)
            refused = True
        else:
            assert perfect is not None and literal_loss(rows, perfect) == 0
            refused = False
        fallback = literal_loss(rows, separator_or_matching_word(rows))
        assert literal_loss(rows, shore_matching_word(rows)) == 0
        if (n, t) == (6, 3):
            assert prices[0] > 3*n+1 and not refused and fallback == 0
        else:
            assert prices[1] > 3*n+1 and refused and fallback == n-t
        results.append((n, t, prices, refused, fallback))
    # A satisfying K3,3 with all local singleton ports directed to the opposite site zero.
    edges = ((0, 1, 2),)*3
    rows, _ = mixed_formula(edges, both_forks=True)
    assert shore_matching_word(rows) is None
    assert BinaryLowSource(Counter(rows)).fit().failed == 0
    return results


def physical_checks():
    rows, _ = mixed_formula(BASE, triple_count=4)
    frames, checks, indices = triangle_inventory(rows, 11319)
    copies = 5
    lift = SocketLift(frames, copies, 2*copies, Random(7141), by_sign=True)
    ordinary = ordinary_rows(tuple(lift.materialize()))
    assert len(frames) == 108 and len({abs(p) for p, _, _ in ordinary}) == 540
    rng = Random(37211)
    switches = {v for v in sorted({abs(i) for _,a,b in ordinary for i in (a,b)}) if rng.randrange(2)}
    switched = [(p, -a if abs(a) in switches else a, -b if abs(b) in switches else b)
                for p,a,b in ordinary]
    reports = []
    for decorated in (False, True):
        groups = print_native(switched, decorated)[2]
        printed = [tuple(reversed(c)) for group in groups for c in group]
        del groups
        rng.shuffle(printed)
        before = numbered_triangle_services(printed)
        after = numbered_triangle_services(printed, shore_or_matching_word)
        general = separated_numbered_pair(printed, 2)
        assert before is not None and after is not None
        assert len(printed) == (405000 if decorated else 307800)
        assert before.old_loss == 2 and before.costs == general.costs == (10, 10)
        assert before.length == after.length == general.block_length == 5
        assert general.method == "signed triangles"
        assert len(after.clauses) == len(rows)
        cert = terminal_paths(after.clauses)
        assert len(cert.paths) == len(cert.cut) == 4
        for item in (before, after, general):
            assert item.costs == tuple(literal_loss(printed, w) for w in item.words)
        assert after.costs == (0, 0) and after.old_loss == 0
        reports.append((len(printed), len(after.words[0]), before.length, before.old_loss,
                        before.costs, after.length, after.costs, general.method, general.costs))
    return checks, indices, reports


if __name__ == "__main__":
    print("Cubic active shores, certified paths, prior costs, independent triple neighborhoods", growth_checks())
    print("Full old incidence spectral comparison", scope_spectrum())
    print("Independent conditional prices, budget decisions and default words", negative_controls())
    print("Private signed inputs with the previous and matching completions", physical_checks())
