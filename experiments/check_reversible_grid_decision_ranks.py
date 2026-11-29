"""Exact cuts, truth tables, CNOT layers and unique-witness ternary SAT controls."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from equality_sign_queries import rank
from reversible_grid_decision_ranks import GridDecision, expander_decision


def adjacency(edges, width):
    rows = [0]*width
    for a, b in edges:
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    return rows


def cross_rank(rows, mask):
    return rank(row & ~mask for i, row in enumerate(rows) if mask >> i & 1)


def prime_rank(matrix, prime):
    pivots = {}
    for row in matrix:
        a = [v % prime for v in row]
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in pivots:
                inv = pow(a[i], -1, prime)
                pivots[i] = [b*inv % prime for b in a]
                break
            scale = a[i]
            a = [(b-scale*c) % prime for b, c in zip(a, pivots[i])]
    return len(pivots)


def scatter(mask):
    words = [0]
    while mask:
        bit = mask & -mask
        words.extend([x | bit for x in words])
        mask ^= bit
    return words


def direct_tables():
    g = GridDecision(2)
    accepts = [g.accepts(word) for word in range(g.all+1)]
    signs = [1-2*g.accepts(word, phase=True) for word in range(g.all+1)]
    graph = adjacency(g.phase_edges, 2*g.n)
    counts = Counter()
    for mask in range(g.all+1):
        row_bits, col_bits = scatter(mask), scatter(g.all ^ mask)
        affine = [[int(accepts[a | b]) for b in col_bits] for a in row_bits]
        phase = [[signs[a | b] for b in col_bits] for a in row_bits]
        h, r = g.affine_cut_dimension(mask), cross_rank(graph, mask)
        for prime in (2, 3, 5):
            assert prime_rank(affine, prime) == 1 << h
        for prime in (3, 5):
            assert prime_rank(phase, prime) == 1 << r
        if len(phase) > len(phase[0]):
            phase = list(zip(*phase))
        canonical = Counter(tuple(row[0]*b for b in row) for row in phase)
        assert len(canonical) == 1 << r and len(set(canonical.values())) == 1
        assert all(sum(x*y for x, y in zip(a, b)) == 0 for a, b in combinations(canonical, 2))
        if 3 <= mask.bit_count() <= 5:
            counts[h] += 1
    assert counts == {1: 2, 2: 68, 3: 96, 4: 16}
    peaks = [0, 0, 0]
    prefix = 0
    for i in range(g.n):
        for v in (i, i+g.n):
            prefix |= 1 << v
            left, right = scatter(prefix), scatter(g.all ^ prefix)
            tables = [[], [], []]
            for a in left:
                rows = [[], [], []]
                for b in right:
                    original = g.shear(a | b)
                    phase_bit = int(g.accepts(original, True))
                    rows[0].append(int(g.accepts(original)))
                    rows[1].append(1-2*phase_bit)
                    rows[2].append(phase_bit)
                for table, row in zip(tables, rows):
                    table.append(row)
            peaks = [max(last, prime_rank(table, 5)) for last, table in zip(peaks, tables)]
    assert peaks == [2, 2, 3]
    return 5*(g.all+1)


def optimal_order(side):
    g = GridDecision(side)
    width = 2*g.n
    ranks = bytearray(g.all+1)
    for mask in range(1, g.all+1):
        ranks[mask] = rank(c for i, c in enumerate(g.columns) if mask >> i & 1)
    cuts = bytearray(ranks[mask]+ranks[g.all ^ mask]-g.n for mask in range(g.all+1))
    costs = bytearray(g.all+1)
    for mask in range(1, g.all+1):
        options, remaining = width, mask
        while remaining:
            bit = remaining & -remaining
            options = min(options, costs[mask ^ bit])
            remaining ^= bit
        costs[mask] = max(cuts[mask], options)
    if side == 2:
        def worst(order):
            prefix = peak = 0
            for i in order:
                prefix |= 1 << i
                peak = max(peak, cuts[prefix])
            return peak
        assert min(map(worst, permutations(range(width)))) == costs[-1]
    minimum_balance = min(cuts[mask] for mask in range(g.all+1)
                          if width <= 3*mask.bit_count() <= 2*width)
    return minimum_balance, costs[-1]


def force_formula(rows, input_bits):
    zeros = (input_bits+1, input_bits+2, input_bits+3)
    assert all(len(row) == len(set(map(abs, row))) == 3 for row in rows)
    first = rows[:7]
    possible = []
    for pins in product((0, 1), repeat=3):
        assignment = dict(zip(zeros, pins))
        if all(any(assignment[abs(v)] ^ (v < 0) for v in row) for row in first):
            possible.append(assignment)
    assert len(possible) == 1
    assignment, = possible
    while True:
        before = len(assignment)
        for row in rows:
            if any((assignment[abs(v)] ^ (v < 0)) for v in row if abs(v) in assignment):
                continue
            remaining = [v for v in row if abs(v) not in assignment]
            if not remaining:
                return None
            if len(remaining) == 1:
                v = remaining[0]
                assignment[abs(v)] = int(v > 0)
        if len(assignment) == before:
            break
    assert set(assignment) == {abs(v) for row in rows for v in row}
    return sum(bit << (v-1) for v, bit in assignment.items())


def native_sign_controls():
    rng = Random(1993)
    tests = literals = 0
    for side in (1, 2, 3, 7):
        g = GridDecision(side)
        inputs = list(range(g.all+1)) if side < 3 else [rng.randrange(g.all+1) for _ in range(80)]
        inputs.extend(g.shear(x | (x << g.n)) for x in (rng.randrange(g.low+1) for _ in range(8)))
        for phase in (False, True):
            reference, _ = g.signed_instance(0, phase)
            for word in inputs:
                rows, extension = g.signed_instance(word, phase)
                assert len(rows) == len(reference)
                for i, (old, new) in enumerate(zip(reference, rows)):
                    if 7 <= i < 7+2*g.n:
                        assert new == ((-old[0] if word >> (i-7) & 1 else old[0]), *old[1:])
                    else:
                        assert old == new
                actual = force_formula(rows, 2*g.n)
                if g.accepts(word, phase):
                    assert actual == extension
                else:
                    assert actual is None
                tests += 1
                literals += len(rows)
    return tests, literals


def gate_controls():
    count = seams = 0
    for side in (1, 2, 3, 4, 8, 17, 32):
        g = GridDecision(side)
        for layer in g.layers:
            assert len({v for gate in layer for v in gate}) == 2*len(layer)
        assert sum(map(len, g.layers)) == 2*side*(side-1)
        graph = adjacency(g.phase_edges, 2*g.n)
        for col in range(1, side):
            sites = sum(1 << j for j in range(g.n) if j % side < col)
            cut = sites | (sites << g.n)
            crossing = sum(((cut >> v) ^ (cut >> w)) & 1 for layer in g.layers for v, w in layer)
            assert g.affine_cut_dimension(cut) == cross_rank(graph, cut) == crossing == side
            seams += 1
        if side <= 3:
            for word in range(g.all+1):
                decoded = g.shear(word)
                assert g.shear(decoded) == word
                syndrome = 0
                for i, col in enumerate(g.columns):
                    if word >> i & 1:
                        syndrome ^= col
                phase = sum((word >> i & 1)*(word >> j & 1) for i, j in g.phase_edges) % 2
                assert g.accepts(word) == (syndrome == 0) and g.accepts(word, True) == phase
                count += 1
    return count, seams


def correlation_controls():
    # An inner-product block saturates the rank/correlation inequality up to its parity.
    tests = 0
    for r in range(1, 8):
        for k in range(r+1):
            if (r-k) % 2:
                continue
            low = (1 << k)-1
            def bent(z):
                return sum((z >> j & 3) == 3 for j in range(k, r, 2)) % 2
            correlation = 0
            for a, b in product(range(1 << r), repeat=2):
                desired = (a & b).bit_count() % 2
                predicted = ((a & b & low).bit_count() + bent(a)+bent(b)) % 2
                correlation += 1 if desired == predicted else -1
            assert correlation > 0 and correlation**2 == 1 << (3*r+k)
            tests += 1
    return tests


def expander_controls():
    rng = Random(9473)
    checked = 0
    for side in (2, 3, 5, 9):
        model = expander_decision(side)
        assert len(model.layers) <= 17
        for layer in model.layers:
            assert len({v for pair in layer for v in pair}) == 2*len(layer)
        graph = adjacency(model.phase_edges, 2*model.n)
        for _ in range(24):
            word = rng.randrange(model.all+1)
            result = model.shear(word)
            assert model.shear(result) == word
            phase = sum((word >> u & 1)*(word >> v & 1) for u, v in model.phase_edges)
            assert model.accepts(word, True) == phase % 2
            # Swapping x and y on the black shore turns the fundamental graph into the phase graph.
            black = (1 << (model.n//2))-1
            exchange = (word ^ (word >> model.n)) & black
            cut = word ^ exchange ^ (exchange << model.n)
            assert model.affine_cut_dimension(cut) == cross_rank(graph, word)
            checked += 1
        rows, extension = model.signed_instance(model.all, phase=True)
        assert force_formula(rows, 2*model.n) == (extension if model.accepts(model.all, True) else None)
    return checked


if __name__ == "__main__":
    direct = direct_tables()
    widths = [optimal_order(side) for side in (1, 2, 3)]
    instances, evaluations = native_sign_controls()
    words, seams = gate_controls()
    sharp = correlation_controls()
    expanders = expander_controls()
    print(f"{direct} literal cut ranks over GF(2), GF(3), GF(5); exact (minimum balanced, "
          f"optimal order) exponents on sides 1,2,3: {widths}.")
    print(f"{instances} unique-or-empty signed 3-CNFs with {evaluations} original signed rows; "
          f"{words} reversible word checks, {seams} sharp vertical seams, {sharp} exact correlations, "
          f"{expanders} expander cut and circuit controls.")
