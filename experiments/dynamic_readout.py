"""Check the one-arc reduction and isotropic slicing against direct enumeration."""

from collections import deque
from itertools import combinations, product
from random import Random


def parity(word):
    return word.bit_count() & 1


def span(rows):
    values = [0]
    for row in rows:
        values.extend([word ^ row for word in values])
    return values


def basis(words):
    rows = {}
    for word in words:
        while word:
            pivot = word.bit_length() - 1
            if pivot not in rows:
                rows[pivot] = word
                break
            word ^= rows[pivot]
    return list(rows.values())


def symplectic(x, y, sites):
    even = sum(1 << (2 * i) for i in range(sites))
    return parity((((x & even) << 1) | ((x >> 1) & even)) & y)


def full_support(x, sites):
    return all((x >> (2 * i)) & 3 for i in range(sites))


def feasible(rows, marks, x):
    return all(not (x >> i & 1) or parity(row & x) == (marks >> i & 1)
               for i, row in enumerate(rows))


def check_paths(rows, root):
    n = len(rows)
    distance = {root: 0}
    queue = deque([root])
    while queue:
        i = queue.popleft()
        for j in range(n):
            if rows[i] >> j & 1 and j not in distance:
                distance[j] = distance[i] + 1
                queue.append(j)
    # For each terminal, test the parity on every shortest path in the layered graph.
    for target in distance:
        values = {root: {(rows[target] >> root) & 1}}
        for i in sorted(distance, key=distance.get):
            for j in distance:
                if distance[j] == 1 + distance[i] and rows[i] >> j & 1:
                    values.setdefault(j, set()).update(
                        old ^ ((rows[target] >> j) & 1) for old in values[i]
                    )
        assert values[target] == {int(target != root)}


def add_arc_controls(original, first, second, third):
    n = len(original)
    a, b, s = (1 << k for k in range(n, n + 3))
    combined = first ^ second ^ third
    rows = list(original) + [first | b | s, second | s, combined | a | b]
    for i in range(n):
        if third >> i & 1:
            rows[i] ^= third ^ (1 << i)
        if first >> i & 1:
            rows[i] |= a
        if second >> i & 1:
            rows[i] |= b
        if combined >> i & 1:
            rows[i] |= s
    return rows


def check_arc_reduction():
    families = paths = 0
    for n in range(1, 4):
        edges = list(combinations(range(n), 2))
        for edge_set in range(1 << len(edges)):
            graph = [0] * n
            for k, (i, j) in enumerate(edges):
                if edge_set >> k & 1:
                    graph[i] |= 1 << j
                    graph[j] |= 1 << i
            for p, q, d in product(range(1 << n), repeat=3):
                rows = add_arc_controls(graph, p, q, d)
                root = 1 << (n + 2)
                original = {
                    x for x in range(1 << n) if feasible(graph, 0, x)
                    and (parity(p & x), parity(q & x), parity(d & x)) == (0, 1, 0)
                }
                expanded = {x for x in range(root, 2 * root) if feasible(rows, root, x)}
                assert expanded == {x | (7 << n) for x in original}
                for x in range(2 * root):
                    bad_sites = int(not (x & root))
                    bad_sites += sum(
                        1 for i, row in enumerate(rows)
                        if x >> i & 1 and parity(row & x) != ((root >> i) & 1)
                    )
                    controls_both_active = (x >> n) & 3 == 3
                    assert bad_sites % 2 == 1 - int(controls_both_active)
                check_paths(rows, n + 2)
                families += 1
                paths += len(rows)
    return families, paths


def slice_cosets(sites, code, offset):
    """Small-instance implementation; brute-force only the Lagrangian extension and matching."""
    work = code[:]
    iso = []
    branches = []
    while work:
        u = work.pop()
        j = next((j for j, v in enumerate(work) if symplectic(u, v, sites)), None)
        iso.append(u)
        if j is None:
            continue
        v = work.pop(j)
        branches.append(v)
        work = [z ^ (u if symplectic(z, v, sites) else 0)
                  ^ (v if symplectic(z, u, sites) else 0) for z in work]
    lag = iso[:]
    for z in range(1, 1 << (2 * sites)):
        if len(lag) == sites:
            break
        if all(not symplectic(z, u, sites) for u in lag) and z not in span(lag):
            lag.append(z)
    assert len(lag) == sites
    all_lag = span(lag)
    for selected in product((0, 1), repeat=sites):
        def projection(z):
            return sum(((z >> (2 * i + bit)) & 1) << i for i, bit in enumerate(selected))

        lifts = {projection(z): z for z in all_lag}
        if len(lifts) == 1 << sites:
            break
    else:
        raise AssertionError("No Lagrangian chart")

    def other(z):
        return sum(((z >> (2 * i + 1 - bit)) & 1) << i for i, bit in enumerate(selected))

    matrix = [
        sum(((other(lifts[1 << j]) >> i) & 1) << j for j in range(sites))
        for i in range(sites)
    ]
    assert all((matrix[i] >> j & 1) == (matrix[j] >> i & 1)
               for i, j in combinations(range(sites), 2))
    diagonal = sum(((row >> i) & 1) << i for i, row in enumerate(matrix))
    full = (1 << sites) - 1
    tests = basis(
        z for z in range(1 << sites) if all(not parity(z & projection(u)) for u in iso)
    )
    assert len(tests) == sites - len(code) + len(branches)
    answers = set()
    for branch in span(branches):
        anchor = offset ^ branch
        anchor_y = full ^ projection(anchor)
        zero_point = anchor ^ lifts[anchor_y]
        marks = full ^ other(zero_point) ^ diagonal
        graph = [
            (row & ~(1 << i)) ^ ((marks ^ (1 << i)) if marks >> i & 1 else 0)
            for i, row in enumerate(matrix)
        ]
        for y in range(1 << sites):
            if not feasible(graph, 0, y) or parity(y & marks):
                continue
            if all(not parity((y ^ anchor_y) & z) for z in tests):
                answers.add(zero_point ^ lifts[y])
    return answers, len(branches)


def check_slicing():
    random = Random(8247)
    counts = {}
    for sites in range(1, 7):
        for size in range(sites + 1):
            for _ in range(10):
                code = []
                while len(code) < size:
                    code = basis(code + [random.randrange(1 << (2 * sites))])
                offset = random.randrange(1 << (2 * sites))
                expected = {offset ^ u for u in span(code) if full_support(offset ^ u, sites)}
                actual, h = slice_cosets(sites, code, offset)
                assert actual == expected
                counts[h] = counts.get(h, 0) + 1
    return counts


def check_degree_example():
    graph = [6, 153, 169, 86, 42, 84, 168, 70]
    probe_masks = (50, 80, 200)
    assignments = [192 ^ shift for shift in span([1, 34, 4, 136, 240])]
    assert set(assignments) == {
        x for x in range(256) if tuple(parity(x & p) for p in probe_masks) == (0, 1, 0)
    }
    evaluations = [
        sum(1 << i for i, row in enumerate(graph) if x >> i & 1 and parity(x & row))
        for x in assignments
    ]
    assert all(word.bit_count() == 2 for word in evaluations)
    variables = 5
    monomials = [sum(1 << i for i in subset) for size in range(variables + 1)
                 for subset in combinations(range(variables), size)]
    positions = {term: index for index, term in enumerate(monomials)}
    # Recover quadratic coefficients by the Boolean finite-difference formula.
    columns = []
    for term in monomials:
        if term.bit_count() > 2:
            break
        coefficient = 0
        for point in range(1 << variables):
            if not (point & ~term):
                coefficient ^= evaluations[point]
        columns.append(coefficient)
    rows = [sum(((value >> i) & 1) << j for j, value in enumerate(columns))
            for i in range(len(graph))]
    assert rows == [192, 68, 1160, 10256, 32800, 17444, 4133, 63549]
    assert len(basis(rows)) == len(basis([row >> 6 for row in rows])) == 7

    def multiply(row, variable):
        answer = 0
        for j, term in enumerate(monomials):
            if row >> j & 1:
                answer ^= 1 << positions[term | (1 << variable)]
        return answer

    for degree in (2, 3):
        # Degree-first pivots identify the span of all lines eligible for multiplication.
        limit = sum(term.bit_count() < degree for term in monomials)
        rows_in_span = basis(rows)
        while 1 not in rows_in_span:
            eligible = [row for row in rows_in_span if row.bit_length() <= limit]
            enlarged = basis(rows_in_span + [
                multiply(row, i) for row in eligible for i in range(variables)
            ])
            if len(enlarged) == len(rows_in_span):
                break
            rows_in_span = enlarged
        assert (1 in rows_in_span) == (degree == 3)


if __name__ == "__main__":
    check_degree_example()
    print("Eight-vertex negative instance has polynomial-calculus refutation degree 3")
    cases, _ = check_arc_reduction()
    print(f"One-arc reductions checked on {cases} labelled graph/probe triples")
    print(f"Isotropic-slice cases by half alternating rank: {check_slicing()}")
