"""Check signed puncture optima and primal/dual incidence certificates on the actual indexed sources."""

from collections import Counter, defaultdict, deque
from itertools import product

import networkx as nx
import z3

from check_distributive_sat_deficiency_on_connected_six_cycle_inputs import connected_controls
from check_physical_sat_matches_against_two_old_center_rules import centered_block
from check_physical_sat_words_on_the_235_and_404_clause_sources import physical_six
from check_words_at_growing_physical_sat_matching_deficiency import chain_requests
from essential_cycle_terms_on_punctured_physical_sat_sources import cyclic_requests
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from ordinary_sat_from_five_neighbor_conflict_components import compile_conflict_components
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource


def distributed(requests):
    return [(*row[:3], lit) for row in requests for lit in row[3:]]


def refute_by_elimination(axioms):
    """Produce ordinary resolution steps with explicit parents in the supplied axiom order."""
    lines = list(map(frozenset, axioms))
    known = {row: i for i, row in enumerate(lines)}
    occurrences = defaultdict(set)
    for i, row in enumerate(lines):
        for literal in row:
            occurrences[literal].add(i)
    names = {abs(literal) for literal in occurrences}
    proof = []
    while names:
        def cost(v):
            a, b = len(occurrences[v]), len(occurrences[-v])
            return a*b, a+b, -v
        pivot = min(names, key=cost)
        names.remove(pivot)
        plus, minus = sorted(occurrences[pivot]), sorted(occurrences[-pivot])
        for i, j in product(plus, minus):
            row = (lines[i] | lines[j]) - {pivot, -pivot}
            if row in known or any(-v in row for v in row):
                continue
            index = len(lines)
            lines.append(row)
            known[row] = index
            proof.append((i, j, pivot))
            if not row:
                return proof
            for literal in row:
                occurrences[literal].add(index)
        for i in plus + minus:
            for literal in lines[i]:
                occurrences[literal].remove(i)
    raise ValueError("the clauses admit a common satisfying assignment")


def replay(axioms, proof, spelling):
    lines = list(map(frozenset, axioms))
    for i, j, v in proof:
        pivot = spelling[v]
        assert pivot in lines[i] and -pivot in lines[j]
        row = (lines[i]-{pivot}) | (lines[j]-{-pivot})
        assert not any(-lit in row for lit in row)
        lines.append(row)
    assert not lines[-1]
    return max(map(len, lines))


def puncture_proof(requests, targets):
    template = physical_six()
    cut = distributed(template[1:]) + [template[0][:3]]
    proof = refute_by_elimination(cut)
    widths = []
    for target in targets:
        actual = distributed(requests[target-403:target]) + [requests[target][:3]]
        spelling = {}
        for source, image in zip(cut, actual, strict=True):
            for v, w in zip(source, image, strict=True):
                signed_image = w if v > 0 else -w
                assert spelling.setdefault(abs(v), signed_image) == signed_image
        assert len(set(map(abs, spelling.values()))) == len(spelling)
        widths.append(replay(actual, proof, spelling))
    return len(proof), widths


def the_six_positions(requests, first):
    """Walk the six actual double terms starting at the first restored puncture."""
    incident = defaultdict(list)
    for i, row in enumerate(requests):
        for v in row[3:]:
            incident[abs(v)].append(i)
    cycle = [first]
    a, b = map(abs, requests[first][3:])
    vertices = [a, b]
    while b != a:
        assert len(incident[b]) == 2
        j, = set(incident[b]) - {cycle[-1]}
        assert j not in cycle
        cycle.append(j)
        b, = set(map(abs, requests[j][3:])) - {b}
        if b != a:
            vertices.append(b)
    assert len(set(vertices)) == len(cycle) == 6
    return cycle, vertices


def cell_rows(old):
    """Identify each complete private pair by the identical five actual row indices."""
    occurs = defaultdict(list)
    for i, row in enumerate(old):
        for lit in row:
            occurs[abs(lit)].append(i)
    classes = defaultdict(list)
    for v, indices in occurs.items():
        assert len(indices) == 5
        classes[tuple(indices)].append(v)
    cells = []
    indexed = set()
    for indices, group in classes.items():
        if len(group) == 1:
            continue
        a, b = sorted(group)
        arms = [[], [], [], []]
        for i in indices:
            assert i not in indexed
            indexed.add(i)
            row = old[i]
            lit, = [v for v in row if abs(v) not in (a, b)]
            arms[int(-a in row)+2*int(-b in row)].append(lit)
        cells.append((a, b, arms))
    assert len(indexed) == len(old)
    return cells


def feasible_without_roots(requests, cycle, forced):
    # Test the literal four-clauses directly, with all other cycle cells using singleton options.
    variables = {abs(lit): z3.Bool(f"x{abs(lit)}") for row in requests for lit in row}
    solver = z3.Solver()
    for i, row in enumerate(requests):
        if i in forced:
            continue
        clauses = [row[:3]] if i in cycle else distributed([row])
        for clause in clauses:
            solver.add(z3.Or([variables[v] if v > 0 else z3.Not(variables[-v]) for v in clause]))
    assert solver.check() == z3.sat
    model = solver.model()
    return {v: int(z3.is_true(model.eval(bit, model_completion=True))) for v, bit in variables.items()}


def literal_section(old, cells, assigned):
    word = dict(assigned)
    for a, b, arms in cells:
        costs = [sum(word.setdefault(abs(v), 0) == (v < 0) for v in arm) for arm in arms]
        corner = costs.index(min(costs))
        word[a], word[b] = corner & 1, corner >> 1
    price = sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in old)
    return word, price


def boundary_prices(opposed):
    requests, pairs = cyclic_requests(1, 15, incompatible=opposed)
    targets, = pairs
    steps, widths = puncture_proof(requests, targets)
    cycle, vertices = the_six_positions(requests, targets[0])
    assert cycle.index(targets[1]) == (1 if opposed else 3)
    for i, j in enumerate(cycle):
        assert all((v < 0) == bool(i % 2) for v in requests[j][3:])
    base = feasible_without_roots(requests, cycle, targets)
    old = regularize_pair_requests(requests).rows
    cells = cell_rows(old)
    names = {abs(v) for row in old for v in row}
    histogram = Counter()
    for pattern in product((0, 1), repeat=6):
        fixed = dict(zip(vertices, pattern, strict=True))
        word, price = literal_section(old, cells, base | fixed)
        assert word.keys() == names and all(word[v] == x for v, x in fixed.items())
        missed = [j for j in targets if any(word[abs(v)] == (v < 0) for v in requests[j][3:])]
        assert all(all(word[abs(v)] == (v < 0) for v in requests[j][:3]) for j in targets)
        assert price == len(missed)
        histogram[price] += 1
    assert histogram == (Counter({1: 32, 2: 32}) if opposed else Counter({0: 4, 1: 24, 2: 36}))
    return steps, widths, sorted(histogram.items()), len(old)*64


def certify_matching(rows):
    """Return a matching, a vertex cover of equal size and a maximizing Hall subfamily."""
    left = [~i for i in range(len(rows))]
    graph = nx.Graph()
    graph.add_nodes_from(left)
    graph.add_edges_from((~i, abs(lit)) for i, row in enumerate(rows) for lit in row)
    pairing = nx.bipartite.hopcroft_karp_matching(graph, left)
    matched = {i: pairing[i] for i in left if i in pairing}
    assert len(set(matched.values())) == len(matched)
    assert all(v in tuple(map(abs, rows[~i])) for i, v in matched.items())
    reachable = set(left)-matched.keys()
    pending = deque(reachable)
    neighbors = set()
    while pending:
        i = pending.popleft()
        for v in graph[i]:
            if v not in neighbors:
                neighbors.add(v)
                assert v in pairing
                if pairing[v] not in reachable:
                    reachable.add(pairing[v])
                    pending.append(pairing[v])
    cover = (set(left)-reachable) | neighbors
    assert len(cover) == len(matched)
    assert all(~i in cover or abs(v) in cover for i, row in enumerate(rows) for v in row)
    deficit = len(rows)-len(matched)
    assert len(reachable)-len(neighbors) == deficit
    return len(rows), len(matched), len(reachable), len(neighbors), deficit


def primitive_covers():
    core = physical_six()
    old, left, right = centered_block()
    tile = chain_requests(1, 0)
    data = [distributed(core[1:]), distributed(old[18:]), distributed(tile)]
    expected = [(806, 784), (470, 447), (10, 8)]
    for rows, (count, names) in zip(data, expected, strict=True):
        assert len(rows) == count and len({abs(v) for row in rows for v in row}) == names
        assert certify_matching(rows)[:2] == (count, names)
    assert set(map(abs, core[0][:3])) <= {abs(v) for row in core[1:] for v in row}
    used = [abs(lit) for row in old[:18] for lit in row[3:]]
    assert len(set(used)) == len(used) == 36
    assert set(used).isdisjoint({left, right, old[1][1], old[2][1]})
    assert set(used).isdisjoint({abs(v) for row in old[18:] for v in row})
    return expected


def encoded_covers(requests):
    old = regularize_pair_requests(requests).rows
    decoded = []
    for _, _, arms in cell_rows(old):
        if all(arms):
            singles = tuple(v[0] for v in arms if len(v) == 1)
            double, = [v for v in arms if len(v) == 2]
            decoded.append((*singles, *double))
    def request_multiset(rows):
        return Counter((frozenset(row[:3]), frozenset(row[3:])) for row in rows)
    assert request_multiset(decoded) == request_multiset(requests)
    direct = certify_matching(distributed(decoded))
    received = ConflictTreeSource(Counter(old))
    chart = compile_conflict_components(received, allow_residual=True)
    cyclic = certify_matching(chart.primary + chart.side)
    return len(old), direct, cyclic


if __name__ == "__main__":
    for opposed in (False, True):
        print("opposed, literal resolution steps/widths, conditional optima, scored rows:",
              opposed, boundary_prices(opposed), flush=True)
    print("direct primitive row/rank certificates:", primitive_covers(), flush=True)
    for t, s, q in ((1, 4, 1), (1, 4, 4), (2, 16, 16)):
        count, direct, cyclic = encoded_covers(connected_controls(t, s, q))
        assert (direct[-1], cyclic[-1]) == (44*t+2+23*q, 2*t+1)
        print("joined units, neutral cells, old rows; rows, rank, Hall size, neighbors, deficit:",
              (t, s, q), count, direct, cyclic, flush=True)
    for t, s in ((1, 15), (2, 4)):
        for opposed in (False, True):
            requests, _ = cyclic_requests(t, s, incompatible=opposed)
            count, direct, cyclic = encoded_covers(requests)
            assert (direct[-1], cyclic[-1]) == ((44+opposed)*t+2, 2*t+1)
            print("punctured units, opposed, old rows, direct and cyclic certificates:",
                  (t, s), opposed, count, direct, cyclic, flush=True)
