"""Verify translation recovery, orbital energies, local Tseitin distributions and the nullity bound."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            break
        part = (part-1) & mask


def parity(bits):
    return bits.bit_count() % 2


def span(rows):
    result = {0}
    for row in rows:
        result |= {x ^ row for x in result}
    return result


def solve_equations(equations, n):
    """Return a particular solution and nullspace generators, or None."""
    pivots = {}
    for row, bit in equations:
        while row and row.bit_length()-1 in pivots:
            other, value = pivots[row.bit_length()-1]
            row ^= other
            bit ^= value
        if row:
            pivots[row.bit_length()-1] = row, bit
        elif bit:
            return None
    def complete(initial, homogeneous):
        x = initial
        for i, (row, bit) in sorted(pivots.items()):
            value = parity(row & x) ^ (0 if homogeneous else bit)
            x |= value << i
        return x
    return complete(0, False), [complete(1 << j, True) for j in range(n) if j not in pivots]


def satisfies(clauses, x):
    return all(x & scope != bad for scope, bad in clauses)


def periodic(n, allowed):
    return {t for t in range(1 << n) if {x ^ t for x in allowed} == allowed}


def two_sat(clauses, n, pins, values):
    graph = [set() for _ in range(2*n)]
    for scope, bad in clauses + [(1 << j, (1 << j) ^ (values & (1 << j)))
                                for j in range(n) if pins & (1 << j)]:
        good = [2*j+(0 if bad & (1 << j) else 1) for j in range(n) if scope & (1 << j)]
        if not good:
            return False
        assert len(good) <= 2
        a, b = good[0], good[-1]
        graph[a ^ 1].add(b)
        graph[b ^ 1].add(a)
    for i in range(2*n):
        graph[i].add(i)
    for middle in range(2*n):
        for reach in graph:
            if middle in reach:
                reach.update(graph[middle])
    return all(2*i+1 not in graph[2*i] or 2*i not in graph[2*i+1] for i in range(n))


def recover_periods(clauses, n):
    cover = 0
    for scope, _ in clauses:
        if scope.bit_count() == 3 and not cover & scope:
            cover |= scope
    outside = ((1 << n)-1) ^ cover
    scopes = [s for s in subsets(outside) if 1 <= s.bit_count() <= 2]
    fibers = {}
    for fixed in subsets(cover):
        residual = [(scope & outside, bad & outside) for scope, bad in clauses
                    if (fixed ^ bad) & scope & cover == 0]
        fibers[fixed] = ({u: {v for v in subsets(u) if two_sat(residual, n, u, v)}
                          for u in scopes} if two_sat(residual, n, 0, 0) else None)
    translations = set()
    for a in subsets(cover):
        equations = [(1 << j, 0) for j in range(n) if cover & (1 << j)]
        possible = True
        for fixed, left in fibers.items():
            right = fibers[fixed ^ a]
            if left is None or right is None:
                if left != right:
                    possible = False
                    break
                continue
            for u in scopes:
                shifts = [v for v in subsets(u) if {w ^ v for w in left[u]} == right[u]]
                if not shifts:
                    possible = False
                    break
                for row in subsets(u):
                    outcomes = {parity(row & v) for v in shifts}
                    if len(outcomes) == 1:
                        equations.append((row, outcomes.pop()))
            if not possible:
                break
        if possible:
            solved = solve_equations(equations, n)
            if solved is not None:
                particular, kernel = solved
                translations.update(a ^ particular ^ b for b in span(kernel))
    return translations


def proof_closure(clauses, n, width):
    current = set(clauses)
    all_bits = (1 << n)-1
    while True:
        updated = set(current)
        for scope, bad in current:
            if scope.bit_count() < width:
                for i in range(n):
                    bit = 1 << i
                    if not scope & bit:
                        updated.update(((scope | bit, bad), (scope | bit, bad | bit)))
        for (s, v), (t, w) in combinations(current, 2):
            opposing = s & t & (v ^ w)
            if opposing.bit_count() != 1:
                continue
            scope = (s | t) & (all_bits ^ opposing)
            if scope.bit_count() <= width:
                updated.add((scope, (v | w) & scope))
        if updated == current:
            return current
        current = updated


def check_orbits(rng):
    stats = Counter()
    for case in range(180):
        n = rng.randint(2, 6)
        clauses = []
        for _ in range(rng.randint(1, 10)):
            u = sum(1 << j for j in rng.sample(range(n), rng.randint(1, min(3, n))))
            clauses.append((u, rng.randrange(1 << n) & u))
        values = range(1 << n)
        good = {x for x in values if satisfies(clauses, x)}
        periods = periodic(n, good)
        assert recover_periods(clauses, n) == periods
        averaged = [sum((x ^ t) & s == v for s, v in clauses for t in periods)
                    for x in values]
        frequencies = [w for w in values if w and sum((-1)**parity(x & w)*averaged[x]
                                                        for x in values)]
        assert {x for x in values if not averaged[x]} == good
        assert len(span(frequencies))*len(periods) == 1 << n
        if case < 24 and n <= 5:
            width = max(s.bit_count() for s, _ in clauses)
            previous = set()
            for p in range(width, n+1):
                closed = proof_closure(clauses, n, p)
                global_shifts = {t for t in values
                                 if all((s,v ^ (s & t)) in closed for s,v in closed)}
                source_based = {t for t in values
                                if all((s,v ^ (s & t)) in closed for s,v in clauses)}
                assert global_shifts == source_based
                assert previous <= global_shifts <= periods
                previous = global_shifts
                stats['closure widths'] += 1
            assert previous == periods
        stats['formulas'] += 1
        stats['checked shifts'] += len(values)
        stats['nonempty formulas'] += bool(good)
    return stats


def check_guarded_family():
    n = 6
    guard = 1 << n
    clauses = [(guard | 1, 0), (guard | (1 << (n-1)), 1 << (n-1))]
    edges = set()
    for i,j in combinations(range(n), 2):
        edge = (1 << i) | (1 << j)
        clauses.append((guard | edge, 1 << i))
        edges.add(edge)
    for d in edges:
        assert sum(scope & d == d for scope, _ in clauses) == 1
    four_edges = {d for d in edges if d < 16}
    flat = four_edges | {d | guard for d in four_edges} | {guard}
    assert len(flat) == 13 and len(span(flat)) == 16
    good = {x for x in range(2*guard) if satisfies(clauses,x)}
    assert good == set(range(guard, 2*guard))
    closed = proof_closure(clauses, n+1, 3)
    assert (guard, 0) in closed
    assert all((s,v ^ (s & t)) in closed for s,v in clauses for t in range(guard))


def check_tseitin():
    # Eighteen-to-twenty-one-bit local restrictions are unnecessary. Enumerate
    # only the actual small cuts and the low-order Walsh moments on each scope.
    edges = [(i, 7+(i+step) % 7) for i in range(7) for step in (0,1,3)]
    vertex_cuts = [sum(1 << j for j, edge in enumerate(edges) if i in edge) for i in range(14)]
    small_shores = {}
    balanced_minimum = len(edges)
    for shore in range(1 << 14):
        boundary = 0
        for i, star in enumerate(vertex_cuts):
            if shore >> i & 1:
                boundary ^= star
        size = shore.bit_count()
        if 3*size < 14:
            small_shores[boundary] = parity(shore & 1)
        elif 3*size <= 28:
            balanced_minimum = min(balanced_minimum, boundary.bit_count())
    t = min(5, balanced_minimum-1)
    assert t >= 4
    checked = 0
    for size in range(t+1):
        for ids in combinations(range(len(edges)), size):
            mask = sum(1 << j for j in ids)
            words = list(subsets(mask))
            constraints = [(v,small_shores[v]) for v in words if v in small_shores]
            allowed = [x for x in words if all(parity(x&v) == b for v,b in constraints)]
            assert allowed
            for v in words:
                value = sum(1-2*parity(x&v) for x in allowed)
                target = (1-2*small_shores[v])*len(allowed) if v in small_shores else 0
                assert value == target
            checked += 1
    return t, checked


def check_nullity(rng):
    stats = Counter()
    for _ in range(160):
        n = rng.randint(2,6)
        t = rng.randint(1,min(10,(1 << n)-1))
        columns = rng.sample(range(1,1 << n),t)
        h = t-(len(span(columns)).bit_length()-1)
        center = rng.randrange(1 << t)
        weights = [rng.randint(1,4) for _ in columns]
        def evaluate(x, rows):
            return sum(parity(x & row) << j for j,row in enumerate(rows))
        source_words = {x: evaluate(x,columns)^center for x in range(1 << n)}
        costs = {x: sum(w for i,w in enumerate(weights) if bad & (1 << i))
                 for x,bad in source_words.items()}
        smallest = min(costs.values())
        good = {x for x,c in costs.items() if c == smallest}
        assert all(source_words[x].bit_count() <= h for x in good)
        proj = [rng.randrange(1 << n) for _ in range(rng.randint(1,n))]
        image = {evaluate(x,proj) for x in good}
        assert len(image) <= len(periodic(len(proj),image))*sum(comb(t,j) for j in range(h+1))
        stats['objectives'] += 1
        stats['optimum assignments'] += len(good)
    return stats


def check_promised_fingerprints(rng):
    # Use GF(16) with modulus X^4+X+1. For n=5,k=2 the union bound is 12.
    def multiply(a,b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & 16:
                a ^= 19
        return result
    def trace(a):
        total = 0
        for _ in range(4):
            total ^= a
            a = multiply(a,a)
        assert total <= 1
        return total
    H = set()
    for t in range(16):
        powers = [1]
        while len(powers) < 5:
            powers.append(multiply(powers[-1],t))
        for u in range(16):
            H.add(sum(trace(multiply(u,p)) << j for j,p in enumerate(powers)))
    def pair_value(x,a,b):
        return parity(a & x)+2*parity(b & x)
    for a,b in combinations(range(1,32),2):
        assert {pair_value(x,a,b) for x in H} == {0,1,2,3}
    for _ in range(150):
        a,b = rng.sample(range(1,32),2)
        table = rng.randrange(16)
        good = {x for x in range(32) if (table >> pair_value(x,a,b)) & 1}
        def fingerprint(v):
            return tuple((v ^ h) in good for h in sorted(H))
        reps = {fingerprint(0): 0}
        kernel = []
        for i in range(5):
            v = 1 << i
            key = fingerprint(v)
            if key in reps:
                kernel.append(v ^ reps[key])
            else:
                reps.update({fingerprint(x ^ v): x ^ v for x in reps.values()})
        assert span(kernel) == periodic(5,good)
    return len(H)


def check_projected_guards():
    for values in range(16):
        z,a,b,c = [bool(values & (1 << i)) for i in range(4)]
        witnesses = [g for g in (False,True) if (z or g or c) and
                     (not a or g) and (not b or g) and (a or b or not g)]
        assert len(witnesses) == int(z or a or b or c)
    checked = 0
    for k in range(3):
        for inner in range(16):
            n = k+3
            good = {x for x in range(1 << n) if x >> 2 or inner & (1 << (x&3))}
            rank = n+1-len(periodic(n,good)).bit_length()
            assert (rank <= k) == (inner == 15)
            checked += 1
    return checked


def check_flat_search(rng):
    checked = 0
    for n in (3,4):
        cube = frozenset(range(1 << n))
        spaces = {frozenset({0})}
        for direction in cube:
            spaces |= {space | {x ^ direction for x in space} for space in spaces}
        candidates = {frozenset(x ^ t for x in space) for space in spaces for t in cube}
        for _ in range(50):
            clauses = []
            for _ in range(rng.randint(1,8)):
                scope = sum(1 << j for j in rng.sample(range(n),rng.randint(1,3)))
                clauses.append((scope,scope & rng.randrange(1 << n)))
            good = frozenset(x for x in cube if satisfies(clauses,x))
            def branch(current,k):
                for scope,bad in clauses:
                    if any((x & scope) == bad for x in current):
                        break
                else:
                    return current
                if not k:
                    return frozenset()
                for row in subsets(scope):
                    if row:
                        child = frozenset(x for x in current if parity((x ^ bad) & row))
                        if child:
                            result = branch(child,k-1)
                            if result:
                                return result
                return frozenset()
            for k in range(n+1):
                actual = branch(cube,k)
                expected = any(len(flat) >= 1 << (n-k) and flat <= good for flat in candidates)
                assert bool(actual) == expected
                if actual:
                    assert actual in candidates and actual <= good and len(actual) >= 1 << (n-k)
                checked += 1
    return checked


def check_single_point_complements():
    tuples_checked = 0
    runs = 0
    for n in range(2, 9):
        k = max(1, n.bit_length() - 1)
        for excluded in (0, (1 << n) - 1, (1 << n) // 3):
            groups = []
            for offset in range(0, n, k):
                width = min(k, n - offset)
                bad = (excluded >> offset) & ((1 << width) - 1)
                groups.append([(v << offset, flag) for v in range(1 << width)
                               for flag in range(1 + int(v != bad))])
            reached = set()
            for labels in product(*groups):
                tuples_checked += 1
                if sum(flag for _, flag in labels) % 2:
                    reached.add(sum(value for value, _ in labels))
            assert reached == set(range(1 << n)) - {excluded}
            runs += 1
    return runs, tuples_checked


def check_gate_compiler():
    # Check three two-input gate tables, with the output pinned to one.
    # Masks cover all 16 functions, including constants and asymmetric gates.
    def output(mask, inputs):
        return (mask >> inputs) & 1

    instances = 0
    error_words = 0
    for left, right, root in product(range(16), repeat=3):
        left_rows = [(a, output(left, a)) for a in range(4)]
        right_rows = [(b, output(right, b)) for b in range(4)]
        root_rows = [c for c in range(4) if output(root, c)]
        expected = {x for x in range(16) if output(root, output(left, x & 3) |
                                                   (output(right, x >> 2) << 1))}
        reached = {a | (b << 2) for (a, l), (b, r), c in
                   product(left_rows, right_rows, root_rows) if l | (r << 1) == c}
        assert reached == expected
        instances += 1
        if left == 6 and right == 8:
            # Verify the entire affine syndrome space, including non-one-hot words.
            columns = ([1 | (l << 3) for _, l in left_rows] +
                       [2 | (r << 4) for _, r in right_rows] +
                       [4 | (c << 3) for c in root_rows])
            rows = [sum(((column >> j) & 1) << i for i, column in enumerate(columns))
                    for j in range(5)]
            goals = [(row, int(j < 3)) for j, row in enumerate(rows)]
            system = solve_equations(goals, len(columns))
            if system:
                origin, basis = system
                feasible = {origin ^ word for word in span(basis)}
            else:
                feasible = set()
            zeros = set()
            for word in range(1 << len(columns)):
                error_words += 1
                assert (word in feasible) == all(parity(word & row) == bit for row, bit in goals)
                if word in feasible:
                    assert word.bit_count() >= 3
                    if word.bit_count() == 3:
                        a = (word & 15).bit_length() - 1
                        b = ((word >> 4) & 15).bit_length() - 1
                        zeros.add(a | (b << 2))
            assert zeros == expected
    return instances, error_words


if __name__ == '__main__':
    rng = Random(623901)
    print('Canonical periods and orbit sums', dict(check_orbits(rng)))
    check_guarded_family()
    print('Guarded complete-graph support and width-three translated proofs passed')
    t, count = check_tseitin()
    print(f'Heawood cut pseudodistributions and all Walsh moments on {count} scopes through order {t}')
    print('Hamming-ball and projection bounds', dict(check_nullity(rng)))
    print('GF(16) hitting points, 465 independent pairs, 150 recovered groups:',
          check_promised_fingerprints(rng))
    print('Finite projected guard thresholds:', check_projected_guards())
    print('Contained flat thresholds:', check_flat_search(rng))
    print('Complement block lifts (instances, one-hot choices):', check_single_point_complements())
    print('Three-gate circuits and full syndrome word checks:', check_gate_compiler())
