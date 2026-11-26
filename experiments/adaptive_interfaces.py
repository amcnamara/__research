"""Finite tests for cubic graph cuts, parallel fibers and input-masked decisions."""
from collections import Counter
from itertools import combinations
from random import Random

from sidon_interfaces import multiply, rank


def parity(word):
    return word.bit_count() & 1


def cubic_graph(bits, modulus):
    return {
        u | (multiply(u, multiply(u, u, bits, modulus), bits, modulus) << bits)
        for u in range(1 << bits)
    }


def independent_frame(dimension, rng):
    basis = []
    while len(basis) < dimension:
        candidate = rng.randrange(1, 1 << dimension)
        if rank([*basis, candidate]) > len(basis):
            basis.append(candidate)
    return basis


def coords(word, frame):
    return sum(parity(word & normal) << j for j, normal in enumerate(frame))


def check_fiber_bounds():
    rng = Random(5017)
    walsh_tests = fiber_directions = concentration_tests = 0
    for bits, modulus in ((2, 7), (3, 11), (4, 19), (5, 37)):
        dim = 2 * bits
        graph = cubic_graph(bits, modulus)
        mass = len(graph)
        for normal in range(1, 1 << dim):
            coef = sum(1 - 2 * parity(word & normal) for word in graph)
            assert coef**2 <= 4 * mass
            walsh_tests += 1
        for _ in range(60):
            frame = independent_frame(dim, rng)
            for codimension in range(dim + 1):
                fibers = 1 << codimension
                populations = Counter(coords(word, frame[:codimension]) for word in graph)
                square_sum = sum(value**2 for value in populations.values())
                assert (square_sum - mass) // 2 < 1 << (dim - codimension)
                assert square_sum * fibers - mass**2 <= 4 * mass * fibers
                total = 0
                for count, value in enumerate(sorted(populations.values(), reverse=True), 1):
                    total += value
                    excess = max(0, total * fibers - count * mass)
                    assert excess**2 <= 4 * mass * count * fibers**2
                    concentration_tests += 1
                fiber_directions += 1
    return walsh_tests, fiber_directions, concentration_tests


def nonempty_subsets(points):
    for size in range(1, len(points) + 1):
        yield from combinations(points, size)


def check_rectangles():
    rng = Random(314159)
    graph = cubic_graph(3, 11)
    total = stars = nonstars = kernel_tests = 0
    # Reorient the whole domain, fix transcript and common bits separately,
    # then enumerate *all* rectangles on the remaining two private axes.
    for _ in range(70):
        frame = independent_frame(6, rng)
        new_graph = {coords(x, frame) for x in graph}
        for base in range(4):
            offset = base << 4
            for rows in nonempty_subsets(range(4)):
                for cols in nonempty_subsets(range(4)):
                    space = {offset | (r << 2) | c for r in rows for c in cols}
                    true = len(space & new_graph)
                    errors = len(space) - true
                    if min(len(rows), len(cols)) > 1:
                        assert 4 * errors >= len(space)
                        nonstars += 1
                    else:
                        assert true * (true - 1) // 2 <= 3
                        stars += 1
                    total += 1
        for direction in range(1, 64):
            selected = {z for z in range(64) if rng.randrange(4) == 0}
            shifted = {z ^ direction for z in selected}
            invariant = selected | shifted
            assert len(invariant & new_graph) <= 2 + len(invariant - new_graph)
            kernel_tests += 1
    return total, stars, nonstars, kernel_tests


def pinned_cnf(bits, modulus):
    graph = cubic_graph(bits, modulus)
    cube = {w & ((1 << bits) - 1): w >> bits for w in graph}
    next_variable = 2 * bits + 1
    clauses = []

    def gate(name, x, y):
        nonlocal next_variable
        z = next_variable
        next_variable += 1
        if name == 'AND':
            clauses.extend([(-x, -y, z), (x, -z), (y, -z)])
        else:
            clauses.extend([(x, y, -z), (-x, -y, -z), (-x, y, z), (x, -y, z)])
        return z

    # Expand each quadratic coordinate by evaluating the cube on weights 1 and 2.
    for j in range(bits):
        terms = [i + 1 for i in range(bits) if (cube[1 << i] >> j) & 1]
        for i, k in combinations(range(bits), 2):
            coeff = cube[(1 << i) | (1 << k)] ^ cube[1 << i] ^ cube[1 << k]
            if (coeff >> j) & 1:
                terms.append(gate('AND', i + 1, k + 1))
        expected = bits + j + 1
        if terms:
            expr = terms[0]
            for term in terms[1:]:
                expr = gate('XOR', expr, term)
            clauses.extend([(-expected, expr), (expected, -expr)])
        else:
            clauses.append((-expected,))
    return clauses, next_variable - 1


def solve_pinned(clauses, variables, inputs, word):
    # Full input pins force every gate through its ordinary equivalence clauses.
    values = {i + 1: (word >> i) & 1 for i in range(inputs)}
    while True:
        known = len(values)
        for clause in clauses:
            if any(abs(lit) in values and values[abs(lit)] == int(lit > 0)
                   for lit in clause):
                continue
            free = [lit for lit in clause if abs(lit) not in values]
            if not free:
                return False
            if len(free) == 1:
                values[abs(free[0])] = int(free[0] > 0)
        if len(values) == known:
            assert known == variables
            return True


def check_pinnings():
    cases = 0
    for bits, modulus in ((2, 7), (3, 11), (4, 19)):
        graph = cubic_graph(bits, modulus)
        clauses, variables = pinned_cnf(bits, modulus)
        assert all(len(clause) <= 3 for clause in clauses)
        for word in range(1 << (2 * bits)):
            assert solve_pinned(clauses, variables, 2 * bits, word) == (word in graph)
            cases += 1
    return cases


def check_formula_trees():
    rng = Random(951)
    and_rows = ((0, 0, 0), (1, 1, 1))
    or_rows = ((0, 0, 0), (1, 1, 0), (1, 0, 1))

    def formula(depth):
        if not depth or rng.randrange(6) == 0:
            return (rng.randrange(4), rng.randrange(2))
        return (rng.choice(('AND', 'OR')), formula(depth - 1), formula(depth - 1))

    def evaluate(node, word):
        if len(node) == 2:
            bit, sign = node
            val = ((word >> bit) & 1) ^ sign
            return val, {0, 1} if val else {0}
        gate, left, right = node
        a, left_requests = evaluate(left, word)
        b, right_requests = evaluate(right, word)
        rows = and_rows if gate == 'AND' else or_rows
        feasible = {p for p, x, y in rows if x in left_requests and y in right_requests}
        truth = (a & b) if gate == 'AND' else (a | b)
        return truth, feasible

    cases = 0
    for _ in range(100):
        tree = formula(5)
        for word in range(16):
            truth, states = evaluate(tree, word)
            assert (1 in states) == truth and 0 in states
            cases += 1
    return cases


def span(normals):
    vectors = {0}
    for normal in normals:
        vectors.update({v ^ normal for v in vectors})
    return vectors


def check_measurement_tree():
    # Four input-pinned sites, two binary branches, and an omitted equality
    # between the row bits on the first and last sites. Extra affine queries
    # may be repeated, shared across branches or dependent only collectively.
    rng = Random(812)
    word_checks = gluing_checks = 0
    for _ in range(70):
        queries = [
            [1 << i] + [rng.randrange(1, 16) for _ in range(rng.randrange(3))]
            for i in range(4)
        ]
        masks = [{coords(x, forms): rng.randrange(4) for x in range(16)}
                 for forms in queries]
        gates = [[tuple(rng.randrange(2) for _ in range(3)) for _ in range(3)]
                 for _ in range(3)]
        sites = [(0,), (1,), (2,), (3,), (0, 1), (2, 3), (0, 1, 2, 3)]
        children = {4: (0, 1), 5: (2, 3), 6: (4, 5)}
        spaces = [span([f for i in scope for f in queries[i]]) for scope in sites]
        cuts = [sorted(spaces[j] & span([f for i in range(4) if i not in scope
                                        for f in queries[i]]))
                for j, scope in enumerate(sites)]
        measurements = [[coords(x, forms) for x in range(16)] for forms in cuts]
        join = {}
        for node, (left, right) in children.items():
            common_forms = sorted(spaces[left] & spaces[right])
            common = [coords(x, common_forms) for x in range(16)]
            transfer = {}
            for x in range(16):
                key = (measurements[left][x], measurements[right][x])
                assert transfer.setdefault(key, measurements[node][x]) == measurements[node][x]
            for x in range(16):
                for y in range(16):
                    key = (measurements[left][x], measurements[right][y])
                    assert (key in transfer) == (common[x] == common[y])
                    gluing_checks += 1
            join[node] = transfer

        def allowed(i, x, row, pin):
            return ((masks[i][coords(x, queries[i])] >> row) & 1
                    and (i not in (0, 3) or row == pin))

        def direct(x, pin):
            states = [{s for s in range(2) if allowed(i, x, s, pin)} for i in range(4)]
            for node, (left, right) in children.items():
                states.append({p for p, l, r in gates[node - 4]
                               if l in states[left] and r in states[right]})
            return 1 in states[-1]

        def supports(pin):
            table = []
            for i in range(4):
                rows = {}
                for x in range(16):
                    for s in range(2):
                        if allowed(i, x, s, pin):
                            # The local raw coordinate is its assigned basis form.
                            rows.setdefault((s, measurements[i][x]), set()).add(x & (1 << i))
                table.append(rows)
            for node, (left, right) in children.items():
                rows = {}
                for p, l, r in gates[node - 4]:
                    for (s, a), vals_l in table[left].items():
                        for (t, b), vals_r in table[right].items():
                            if (s, t) != (l, r) or (a, b) not in join[node]:
                                continue
                            parent = (p, join[node][a, b])
                            rows.setdefault(parent, set()).update(x ^ y for x in vals_l
                                                                 for y in vals_r)
                table.append(rows)
            return table[-1].get((1, 0), set())

        support = supports(0) | supports(1)
        for x in range(16):
            assert (x in support) == (direct(x, 0) or direct(x, 1))
            word_checks += 1
    return word_checks, gluing_checks


if __name__ == '__main__':
    walsh, directions, concentration = check_fiber_bounds()
    rectangles, stars, nonstars, kernels = check_rectangles()
    print(f'{walsh} Walsh coefficients, {directions} parallel directions, '
          f'{concentration} cumulative fiber bounds')
    print(f'{rectangles} rectangles ({stars} stars, {nonstars} nonstars), '
          f'{kernels} kernel checks, {check_pinnings()} pinned 3-CNFs, '
          f'{check_formula_trees()} masked formula-tree decisions')
    words, gluings = check_measurement_tree()
    print(f'{words} measurement-tree decisions, {gluings} child gluing tests')
