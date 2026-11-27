"""Exact checks for reading a uniform physical edge of a perfect NAE word."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product


def rail(literal):
    return 2 * (abs(literal) - 1) + (literal < 0)


def logical_graph(n, clauses):
    degrees = Counter(abs(lit) for clause in clauses for lit in clause)
    edges = []
    for i in range(1, n + 1):
        edges.extend([(rail(i), rail(-i))] * (2 * degrees[i]))
    for clause in clauses:
        assert len({abs(lit) for lit in clause}) == 3
        edges.extend(combinations(map(rail, clause), 2))
    assert len(edges) == 9 * len(clauses)
    return edges


def different(word, u, v):
    return ((word >> u) ^ (word >> v)) & 1


def cut(word, edges):
    return sum(different(word, u, v) for u, v in edges)


def failures(word, clauses):
    count = 0
    for clause in clauses:
        bits = [((word >> (abs(lit) - 1)) & 1) ^ (lit < 0) for lit in clause]
        count += bits[0] == bits[1] == bits[2]
    return count


def logical_control(n, clauses):
    edges = logical_graph(n, clauses)
    scores = Counter()
    for word in range(1 << (2 * n)):
        score = cut(word, edges)
        scores[score] += 1
        corrected = word
        decoded = 0
        for i in range(n):
            decoded |= ((word >> (2 * i)) & 1) << i
            if not different(corrected, 2 * i, 2 * i + 1):
                corrected ^= 1 << (2 * i + 1)
                new_score = cut(corrected, edges)
                assert new_score >= score
                score = new_score
        assert score == 8 * len(clauses) - 2 * failures(decoded, clauses)
    optimum = max(scores)
    minimum = min(failures(word, clauses) for word in range(1 << n))
    assert optimum == 8 * len(clauses) - 2 * minimum
    return scores, minimum


def path_control():
    checked = 0
    for left, right in product((0, 1), repeat=2):
        count = total = 0
        edges = Counter()
        for a, b in product((0, 1), repeat=2):
            path = (left, a, b, right)
            pairs = list(zip(path, path[1:]))
            cuts = sum(u != v for u, v in pairs)
            multiplicity = 0
            for leaves in product((0, 1), repeat=3):
                if all(not (u == v == leaf) for (u, v), leaf in zip(pairs, leaves)):
                    multiplicity += 1
                    for j, (u, v) in enumerate(pairs):
                        edges[j] += u != v
            assert multiplicity == 1 << cuts
            count += multiplicity
            total += multiplicity * cuts
            checked += 1
        assert (count, total) == ((13, 24) if left == right else (14, 30))
        assert edges[0] == edges[1] == edges[2] == total // 3
    return checked


def physical_graph(n, edges, copies):
    triples = []
    groups = []
    next_id = 2 * n
    for u, v in edges:
        paths = []
        for _ in range(copies):
            a, b, leaf0, leaf1, leaf2 = range(next_id, next_id + 5)
            next_id += 5
            paths.append(((u, a, b, v), (leaf0, leaf1, leaf2)))
            triples.extend(((u, a, leaf0), (a, b, leaf1), (b, v, leaf2)))
        groups.append(paths)
    return triples, groups


def eliminate(factors, variable):
    # Pairs hold an exact perfect-word count and sum of cut edges. Multiplying
    # two rows combines independent assignments and adds their observed cuts.
    involved = [(scope, table) for scope, table in factors if variable in scope]
    kept = [(scope, table) for scope, table in factors if variable not in scope]
    others = tuple(sorted({v for scope, _ in involved for v in scope} - {variable}))
    order = others + (variable,)
    local = [(tuple(order.index(v) for v in scope), table) for scope, table in involved]
    result = {}
    for values in product((0, 1), repeat=len(others)):
        mass = moment = 0
        for bit in (0, 1):
            assignment = values + (bit,)
            weight, score = 1, 0
            for indices, table in local:
                w, s = table[tuple(assignment[j] for j in indices)]
                weight, score = weight * w, score * w + weight * s
            mass += weight
            moment += score
        result[values] = mass, moment
    kept.append((others, result))
    return kept


def physical_totals(n, edges, copies):
    triples, groups = physical_graph(n, edges, copies)
    occurrences = Counter(site for row in triples for site in row)
    assert all(occurrences[u] >= 2 and occurrences[v] >= 2 and occurrences[leaf] == 1
               for u, v, leaf in triples)
    table = {}
    for u, v, leaf in product((0, 1), repeat=3):
        weight = int(not (u == v == leaf))
        if weight:
            assert (u != v) + (u != leaf) + (v != leaf) == 2
        table[(u, v, leaf)] = weight, weight * (u != v)
    factors = [(scope, table) for scope in triples]
    for _, _, leaf in triples:
        factors = eliminate(factors, leaf)
    for paths in groups:
        for sites, _ in paths:
            for v in sites[1:3]:
                factors = eliminate(factors, v)
    for v in range(2 * n):
        factors = eliminate(factors, v)
    weight, score = 1, 0
    for scope, part in factors:
        assert not scope
        w, s = part[()]
        weight, score = weight * w, score * w + weight * s
    return weight, score


def thermal_prediction(histogram, edge_count, copies):
    weights = {k: count * 13 ** (copies * (edge_count - k)) * 14 ** (copies * k)
               for k, count in histogram.items()}
    partition = sum(weights.values())
    mean_cut = Fraction(sum(k * w for k, w in weights.items()), partition)
    density = Fraction(8, 13) + Fraction(9, 91) * mean_cut / edge_count
    return partition, mean_cut, density


def doubled(clauses):
    return [signed for clause in clauses for signed in (clause, tuple(-lit for lit in clause))]


def switch_solution(clauses):
    # Variable labels and clause labels are nodes of the signed incidence graph.
    adj = defaultdict(list)
    for k, clause in enumerate(clauses):
        for lit in clause:
            var, cell = ('v', abs(lit)), ('c', k)
            adj[var].append((cell, lit < 0))
            adj[cell].append((var, lit < 0))
    labels = {}
    for start in adj:
        if start in labels:
            continue
        labels[start] = 0
        todo = deque([start])
        while todo:
            v = todo.popleft()
            for u, sign in adj[v]:
                needed = labels[v] ^ sign
                if u in labels:
                    if labels[u] != needed:
                        return None
                else:
                    labels[u] = needed
                    todo.append(u)
    return labels


def gauge_controls():
    unsigned = [(1, 2, 3), (3, 4, 5)]
    n = 5
    reference = logical_graph(n, doubled(unsigned))
    raw_reference, target_paths = physical_graph(n, reference, 2)
    target_triples = Counter(tuple(sorted(row)) for row in raw_reference)
    matched = 0
    for bits in product((0, 1), repeat=6):
        clauses = [tuple(-v if bits[3 * j + k] else v for k, v in enumerate(clause))
                   for j, clause in enumerate(unsigned)]
        labels = switch_solution(clauses)
        assert labels is not None
        mapping = {rail(lit): rail(-lit if labels['v', abs(lit)] else lit)
                   for v in range(1, n + 1) for lit in (v, -v)}
        for j, clause in enumerate(clauses):
            assert all(mapping[rail(lit)] == rail(-abs(lit) if labels['c', j] else abs(lit)) for lit in clause)
        edges = logical_graph(n, doubled(clauses))
        triples, paths = physical_graph(n, edges, 2)
        by_edge = defaultdict(list)
        for j, edge in enumerate(reference):
            by_edge[tuple(sorted(edge))].append(j)
        for edge, copies in zip(edges, paths):
            new_edge = tuple(mapping[i] for i in edge)
            target = by_edge[tuple(sorted(new_edge))].pop()
            for (a, leaves), (b, targets) in zip(copies, target_paths[target]):
                if new_edge != reference[target]:
                    b = b[::-1]
                    targets = targets[::-1]
                mapping.update(zip(a[1:3], b[1:3]))
                mapping.update(zip(leaves, targets))
        assert all(not remaining for remaining in by_edge.values())
        assert len(set(mapping.values())) == len(mapping) == 2 * n + 10 * len(edges)
        assert Counter(tuple(sorted(mapping[v] for v in row)) for row in triples) == target_triples
        matched += 1
    assert switch_solution([(1, 2, 3), (-1, 2, 4)]) is None
    return matched


def run():
    # The four signs modulo whole-clause complement forbid all four NAE
    # complement pairs. Replacing the last clause by a duplicate leaves one.
    all_pairs = [(1, 2, 3), (1, -2, 3), (1, 2, -3), (1, -2, -3)]
    fixtures = [(3, [(1, -2, 3)]), (4, [(1, -2, 3), (-2, -3, 4)]),
                (3, all_pairs), (3, all_pairs[:-1] + [all_pairs[0]]), (3, doubled(all_pairs))]
    word_count = physical_count = 0
    high_bias = []
    for n, clauses in fixtures:
        edges = logical_graph(n, clauses)
        hist, violations = logical_control(n, clauses)
        word_count += sum(hist.values())
        for copies in (1, 2):
            count, cut_total = physical_totals(n, edges, copies)
            expected, _, density = thermal_prediction(hist, len(edges), copies)
            assert count == expected
            assert Fraction(cut_total, count * 3 * copies * len(edges)) == density
            physical_count += 1
        if clauses == all_pairs or clauses == all_pairs[:-1] + [all_pairs[0]]:
            _, mean_cut, density = thermal_prediction(hist, len(edges), 64)
            assert Fraction(0) < max(hist) - mean_cut < Fraction(1, 100)
            high_bias.append((violations, density))
    assert [k for k, _ in high_bias] == [1, 0] and high_bias[0][1] < high_bias[1][1]
    print(f'{path_control()} endpoint/interior path rows, {word_count} decoded rail words, '
          f'{physical_count} exact printed-clause partitions and cut densities')
    print(f'64 paths per logical edge: unsatisfiable density {float(high_bias[0][1]):.8f}, '
          f'satisfiable density {float(high_bias[1][1]):.8f}')
    print(f'{gauge_controls()} acyclic signings with explicit isomorphisms of all physical triples')


if __name__ == '__main__':
    run()
