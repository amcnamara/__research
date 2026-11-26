"""Finite checks of private neighborhood recognition, dual flat projection and K4 lifts."""

from collections import deque
from itertools import combinations, product
from random import Random


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def union(rows):
    result = 0
    for row in rows:
        result |= row
    return result


def augment_matching(left_neighbors, right_size):
    owner = [-1] * right_size
    def augment(u, seen):
        for v in left_neighbors[u]:
            if v in seen:
                continue
            seen.add(v)
            if owner[v] < 0 or augment(owner[v], seen):
                owner[v] = u
                return True
        return False
    for u in range(len(left_neighbors)):
        augment(u, set())
    return owner


def value(literal, bits):
    return bool(bits & (1 << (abs(literal)-1))) == (literal > 0)


def true_clause(clause, bits):
    return any(value(literal, bits) for literal in clause)


def test_recognizer(rng):
    counts = [0, 0]
    for _ in range(250):
        n, m = rng.randint(1, 6), rng.randint(2, 8)
        adj = [rng.sample(range(m), rng.randint(1, min(4, m))) for _ in range(n)]
        owner = augment_matching(adj, m)
        if len({v for v in owner if v >= 0}) < n:
            continue
        right = [1 << (n+c) if v < 0 else 1 << v for c, v in enumerate(owner)]
        sinks = union(r for c, r in enumerate(right) if owner[c] < 0)
        arcs = [union(right[c] for c in row) for row in adj]
        clauses = [union(1 << c for c in row) for row in adj]
        vars_mask = (1 << n)-1
        def reach_out(mask):
            return union(row for v, row in enumerate(arcs) if mask & (1 << v)) & ~mask
        for u in subsets(vars_mask):
            touched = union(row for v, row in enumerate(clauses) if u & (1 << v))
            d = max(j.bit_count() - sum(bool(row & j) for v, row in enumerate(clauses)
                                        if u & (1 << v)) for j in subsets(touched))
            out = reach_out(u)
            assert out.bit_count() == d == touched.bit_count()-u.bit_count()
            safe = vars_mask & ~out
            while True:
                new = sum(1 << v for v in range(n) if safe & (1 << v)
                          and not arcs[v] & ~(safe | out))
                if new == safe:
                    break
                safe = new
            assert u & ~safe == 0 and reach_out(safe) & ~out == 0
            assert safe & (sinks & ~out) == 0
            counts[1] += 1
        check_minimum_blocks(clauses, m)
        counts[0] += 1
    return counts


def minimum_seed_cut(clause_masks, m, seed):
    """Source-side variables of one maximum-cardinality minimum closure cut."""
    n = len(clause_masks)
    source, sink = n+m, n+m+1
    capacity = [[0] * (sink+1) for _ in range(sink+1)]
    big = n*(n+2) + m*(n+1) + 1
    for v, row in enumerate(clause_masks):
        capacity[source][v] = n + 2 + (big if v == seed else 0)
        for c in range(m):
            if row & (1 << c):
                capacity[v][n+c] = big
    for c in range(m):
        capacity[n+c][sink] = n+1
    _, reachable = max_flow_cut(capacity, source, sink)
    return sum(1 << v for v in range(n) if v in reachable)


def max_flow_cut(capacity, source, sink):
    total = 0
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            v = queue.popleft()
            for u, cap in enumerate(capacity[v]):
                if cap > 0 and u not in parent:
                    parent[u] = v
                    queue.append(u)
        if sink not in parent:
            return total, parent
        path = []
        u = sink
        while u != source:
            path.append((parent[u], u))
            u = parent[u]
        change = min(capacity[a][b] for a, b in path)
        total += change
        for a, b in path:
            capacity[a][b] -= change
            capacity[b][a] += change


def check_minimum_blocks(clause_masks, m):
    n = len(clause_masks)
    def neighborhood(u):
        return union(row for v, row in enumerate(clause_masks) if u & (1 << v))
    costs = {u: neighborhood(u).bit_count()-u.bit_count()
             for u in range(1, 1 << n)}
    eta = min(costs.values())
    optimum = [u for u in costs if costs[u] == eta]
    maximal = {u for u in optimum if not any(u != w and u & ~w == 0 for w in optimum)}
    cuts = {minimum_seed_cut(clause_masks, m, v) for v in range(n)}
    assert maximal == {u for u in cuts if costs[u] == eta}
    for h in range(2, len(maximal)+1):
        for chosen in combinations(maximal, h):
            assert sum(u.bit_count() for u in chosen) == union(chosen).bit_count()
            touched = [neighborhood(u) for u in chosen]
            repeats = sum(a.bit_count() for a in touched) - union(touched).bit_count()
            assert repeats <= eta*(h-1)-1


def test_signatures(rng):
    ranks = {}
    assignments = 0
    rank_two = 0
    tight_ranks = {}
    for _ in range(300):
        n, b, m = rng.randrange(1, 5), rng.randrange(1, 5), rng.randrange(1, 8)
        priv, guards = [], []
        for _ in range(m):
            vs = rng.sample(range(1, n+b+1), rng.randint(1, min(3, n+b)))
            lits = [v if rng.randrange(2) else -v for v in vs]
            priv.append([a for a in lits if abs(a) <= n])
            guards.append([(1 if a > 0 else -1)*(abs(a)-n) for a in lits if abs(a) > n])
        e = (1 << m)-1
        rank = {}
        private_satisfies = []
        for x in range(1 << n):
            private_satisfies.append(sum(1 << i for i, clause in enumerate(priv)
                                         if true_clause(clause, x)))
        for s in subsets(e):
            neighbors = [[abs(lit)-1 for lit in row] for i, row in enumerate(priv)
                         if s & (1 << i)]
            rank[s] = sum(v >= 0 for v in augment_matching(neighbors, n))
        rd = {s: s.bit_count() + rank[e ^ s] - rank[e] for s in subsets(e)}
        closure = {s: sum(1 << i for i in range(m) if rd[s | (1 << i)] == rd[s])
                   for s in subsets(e)}
        def feasible(dead):
            return any((satisfied | dead) == e for satisfied in private_satisfies)
        bad = [s for s in subsets(e) if closure[s] == s and not feasible(s)]
        maximal = [s for s in bad if not any(s != q and (s | q) == q for q in bad)]
        for s in subsets(e):
            assert feasible(s) == feasible(closure[s])
        d = rd[e]
        parallel_classes = {closure[1 << i] & ~closure[0] for i in range(m)
                            if rd[1 << i] == 1}
        variable_sets = [{abs(a) for i, row in enumerate(priv) if part & (1 << i)
                          for a in row} for part in parallel_classes]
        separated = all(a.isdisjoint(b) for a, b in combinations(variable_sets, 2))
        failed = [part for part in parallel_classes if not feasible(e ^ part)]
        optimum = min((e & ~satisfied).bit_count() for satisfied in private_satisfies)
        assert (optimum == d) == (separated and len(failed) == d)
        if separated:
            for dead in subsets(e):
                assert feasible(dead) == all(dead & part for part in failed)
        if optimum == d:
            tight_ranks[d] = tight_ranks.get(d, 0)+1
        ranks[d] = ranks.get(d, 0) + 1
        for y in range(1 << b):
            dead = sum(1 << i for i, clause in enumerate(guards) if true_clause(clause, y))
            assert feasible(dead) == all(dead & ~q for q in maximal)
            if d == 2:
                hits = {closure[1 << i] for i in range(m) if dead & (1 << i)
                        and rd[1 << i] != 0}
                compact = feasible(0) or len(hits) >= 2 or any(feasible(q) for q in hits)
                assert feasible(dead) == compact
                rank_two += 1
            assignments += 1
    return ranks, assignments, rank_two, tight_ranks


def test_k4():
    priv = [(-1, 2), (-3, 4)] + [(p, q) for p in (1, -2) for q in (3, -4)]
    for guards in range(16):
        good = [x for x in range(16) if all(true_clause(c, x) or
                                             (i >= 2 and guards & (1 << (i-2)))
                                             for i, c in enumerate(priv))]
        assert bool(good) == bool(guards)
    for deleted in range(6):
        assert any(all(i == deleted or true_clause(c, x) for i, c in enumerate(priv))
                   for x in range(16))
    for s in range(1, 16):
        touched = sum(any(s & (1 << (abs(a)-1)) for a in clause) for clause in priv)
        assert touched-s.bit_count() >= 2
    # Exhaustively check the per-block charge, including each choice of two
    # positions for the first public guard and arbitrary selected private bits.
    for first in combinations(range(4), 2):
        for public in range(4):
            for s in range(16):
                if not (s or public):
                    continue
                touched = 0
                for i, c in enumerate(priv):
                    private_touches = any(s & (1 << (abs(a)-1)) for a in c)
                    public_touches = i >= 2 and public & (1 if i-2 in first else 2)
                    touched += bool(private_touches or public_touches)
                assert 4*(touched-s.bit_count()) - public.bit_count() >= 4


def local_modes(clauses, block_vars):
    """Return possible sets of local matroid bases, each basis indexed by clause."""
    variable_ids = set(block_vars)
    rows = [[a for a in clause if abs(a) in variable_ids] for clause in clauses]
    touched = sum(1 << c for c, row in enumerate(rows) if row)
    m = len(clauses)
    right = {v: j for j, v in enumerate(block_vars)}
    patterns = []
    for bits in range(1 << len(block_vars)):
        x = sum(1 << (v-1) for j, v in enumerate(block_vars) if bits & (1 << j))
        patterns.append(sum(1 << c for c, row in enumerate(rows) if true_clause(row, x)))
    def primal_rank(chosen):
        adj = [[right[abs(a)] for a in rows[c]] for c in range(m) if chosen & (1 << c)]
        return sum(v >= 0 for v in augment_matching(adj, len(right)))
    full_rank = primal_rank(touched)
    d = touched.bit_count()-full_rank
    if d > 2:
        return None
    def dual_rank(s):
        return s.bit_count()+primal_rank(touched ^ s)-full_rank
    def allows(s):
        return any(touched & ~(s | pattern) == 0 for pattern in patterns)
    if allows(0):
        return [(0,)]
    active = [1 << c for c in range(m) if touched & (1 << c) and dual_rank(1 << c)]
    if d == 1:
        return [tuple(active)]
    assert d == 2
    pairs = tuple(a | b for a, b in combinations(active, 2) if dual_rank(a | b) == 2)
    good = tuple(a for a in active if allows(a))
    if not good:
        return [pairs]
    bad_set = union(a for a in active if a not in good)
    if not any(p & ~bad_set == 0 for p in pairs):
        return [good]
    return [good, pairs]


def joint_flow(selected, capacities):
    m = len(capacities)
    source, next_node = 0, 1+len(selected)+m
    arcs = []
    target = 0
    for i, bases in enumerate(selected, 1):
        d = bases[0].bit_count()
        target += d
        arcs.append((source, i, d))
        remaining = union(bases)
        while remaining:
            first = remaining & -remaining
            group = [c for c in range(m) if remaining & (1 << c)
                     and (d == 1 or (first | (1 << c)) not in bases)]
            for c in group:
                arcs.append((next_node, 1+len(selected)+c, 1))
                remaining ^= 1 << c
            arcs.append((i, next_node, 1))
            next_node += 1
    sink = next_node
    arcs.extend((1+len(selected)+c, sink, cap) for c, cap in enumerate(capacities))
    matrix = [[0]*(sink+1) for _ in range(sink+1)]
    for a, b, cap in arcs:
        matrix[a][b] += cap
    value, _ = max_flow_cut(matrix, source, sink)
    return value == target


def joint_rado_check(clauses, groups, exterior):
    modes = [local_modes(clauses, group) for group in groups]
    if any(mode is None for mode in modes):
        return None
    owners = [sum(any(abs(a) in group for a in clause) for group in groups)
              for clause in clauses]
    private = [v for group in groups for v in group]
    checked = rejections = 0
    for bits in range(1 << len(exterior)):
        z = sum(1 << (v-1) for j, v in enumerate(exterior) if bits & (1 << j))
        boundaries = [any(abs(a) in exterior and value(a, z) for a in clause)
                      for clause in clauses]
        expected = any(all(true_clause(clause, z|x) for clause in clauses)
                       for y in range(1 << len(private))
                       for x in [sum(1 << (v-1) for j, v in enumerate(private)
                                   if y & (1 << j))])
        result = False
        if all(t or hit for t, hit in zip(owners, boundaries)):
            slots = [[c]*(t-1+hit) for c, (t, hit) in enumerate(zip(owners, boundaries))]
            # Independent direct-sum bases are tuples of constituent bases.
            # Explicit slot-to-occurrence matching is independent of local SAT.
            live = [c for copies in slots for c in copies]
            for selected in product(*modes):
                possible = False
                for bases in product(*selected):
                    chosen = [c for basis in bases for c in range(len(clauses))
                              if basis & (1 << c)]
                    adj = [[slot for slot, c in enumerate(live) if c == row]
                           for row in chosen]
                    match = augment_matching(adj, len(live))
                    if sum(v >= 0 for v in match) == len(chosen):
                        possible = True
                        break
                assert joint_flow(selected, [len(copies) for copies in slots]) == possible
                result |= possible
        assert result == expected, (clauses, groups, z, expected, modes)
        checked += 1
        rejections += not result
    return checked, rejections, sum(len(mode) > 1 for mode in modes), max(owners, default=0)


def test_joint(rng):
    fixed = [
        ([(1, 2), (1, -2), (-1, 2, 3)], [[1], [2]], [3]),
        ([(1, 2), (-1,), (-2, 3)], [[1], [2]], [3]),
        ([(1, 2, 3), (-1,), (-2,), (-3,)], [[1], [2], [3]], []),
        ([(1, 2), (-1,), (-2,), (3,)], [[1], [2]], [3]),
    ]
    cases = fixed[:]
    for _ in range(600):
        sizes = [rng.randint(1, 2) for _ in range(rng.randint(2, 3))]
        groups = [list(range(1+sum(sizes[:i]), 1+sum(sizes[:i+1])))
                  for i in range(len(sizes))]
        n = sum(sizes)
        exterior = list(range(n+1, n+1+rng.randint(0, 2)))
        pool = list(range(1, n+len(exterior)+1))
        clauses = []
        for _ in range(rng.randint(2, 7)):
            chosen = rng.sample(pool, rng.randint(1, min(3, len(pool))))
            clauses.append(tuple(v if rng.randrange(2) else -v for v in chosen))
        cases.append((clauses, groups, exterior))
    counts = [0]*5
    for case in cases:
        result = joint_rado_check(*case)
        if result is None:
            continue
        checked, rejections, mixed, max_overlap = result
        for j, value in enumerate((1, checked, rejections, mixed > 0, max_overlap > 1)):
            counts[j] += value
    return counts


def test_signed_terminals(rng):
    """Independently compare token rank with the existential projection."""
    totals = [0, 0, 0]
    for _ in range(500):
        m = rng.randint(1, 7)
        variables = rng.randint(2, 5)
        dimension = rng.randint(1, 3)
        columns = [rng.randrange(1 << dimension) for _ in range(m)]
        guards = [rng.sample([i for i in range(-variables, variables+1) if i],
                             rng.randrange(1, min(4, 2*variables)+1)) for _ in range(m)]
        unconditional = rng.randrange(1 << m) & rng.randrange(1 << m)
        all_slots = (1 << m)-1
        def rank(mask):
            pivots = {}
            for i, column in enumerate(columns):
                if not mask & (1 << i):
                    continue
                x = column
                while x and x.bit_length() in pivots:
                    x ^= pivots[x.bit_length()]
                if x:
                    pivots[x.bit_length()] = x
            return len(pivots)
        base = rank(unconditional)
        r = rank(all_slots)-base
        def contracted(mask):
            return rank(unconditional | mask)-base
        def support(a):
            return sum(1 << i for i in range(m) if a in guards[i]) & ~unconditional
        chosen = [i for i in range(1, variables+1)
                  if contracted(support(i)) <= 1 and contracted(support(-i)) <= 1]
        if not chosen:
            continue
        retained = [i for i in range(1, variables+1) if i not in chosen]
        for z in range(1 << len(retained)):
            fixed = union(support(v if z & (1 << j) else -v) for j, v in enumerate(retained))
            actual = any(contracted(fixed | union(support(v if full & (1 << j) else -v)
                                                   for j, v in enumerate(chosen))) == r
                         for full in range(1 << len(chosen)))
            tokens = [support(v) | support(-v) for v in chosen]
            tokens.extend(1 << i for i in range(m) if fixed & (1 << i))
            predicted = False
            for basis in subsets(all_slots & ~unconditional):
                if basis.bit_count() != r or contracted(basis) != r:
                    continue
                adj = [[j for j, t in enumerate(tokens) if t & (1 << i)]
                       for i in range(m) if basis & (1 << i)]
                if sum(v >= 0 for v in augment_matching(adj, len(tokens))) == r:
                    predicted = True
                    break
            assert actual == predicted
            totals[1] += 1
            totals[2] += not predicted
        totals[0] += 1
    return totals


def test_mixed_reduction():
    source = [(1, -2, 3), (1, 2, -3), (-1, 2, 3)]
    # Each source variable already occurs in three clauses, so tripling is redundant.
    cycles = {v: [] for v in (1, 2, 3)}
    copy_clauses = []
    next_id = 1
    for clause in source:
        split = []
        for a in clause:
            cycles[abs(a)].append(next_id)
            split.append(next_id if a > 0 else -next_id)
            next_id += 1
        copy_clauses.append(tuple(split))
    for cycle in cycles.values():
        copy_clauses.extend((-v, cycle[(i+1) % len(cycle)]) for i, v in enumerate(cycle))
    n = next_id-1
    rows = [sum(1 << c for c, clause in enumerate(copy_clauses) if v in map(abs, clause))
            for v in range(1, n+1)]
    for u in range(1, 1 << n):
        touched = union(row for v, row in enumerate(rows) if u & (1 << v))
        assert (touched.bit_count()-u.bit_count() == 2 if u.bit_count() == 1
                else touched.bit_count()-u.bit_count() >= 3)
    check_minimum_blocks(rows, len(copy_clauses))
    assert all(len(local_modes(copy_clauses, [v])) == 2 for v in range(1, n+1))
    assert sum(all(true_clause(c, x) for c in copy_clauses) for x in range(1 << n)) == sum(
        all(true_clause(c, x) for c in source) for x in range(8))

    hidden = [c for c in copy_clauses if len(c) == 3]
    groups = [[v] for v in range(1, n+1)]
    topological = []
    for edge in (c for c in copy_clauses if len(c) == 2):
        a, b, c, d = range(next_id, next_id+4)
        next_id += 4
        groups.append([a, b, c, d])
        topological.extend((-b, -a, c, -d, d, -c, a, b))
        hidden += [(-a,b), (-c,d), (a,c), (a,-d), (-b,c,edge[0]), (-b,-d,edge[1])]
    order = {literal: i for i, literal in enumerate(topological)}
    for clause in hidden:
        if len(clause) == 2:
            a, b = clause
            assert order[-a] < order[b] and order[-b] < order[a]
    rows = [sum(1 << c for c, clause in enumerate(hidden) if v in map(abs, clause))
            for v in range(1, next_id)]
    for group in groups:
        expected = sum(1 << (v-1) for v in group)
        assert all(minimum_seed_cut(rows, len(hidden), v-1) == expected for v in group)
        mode = local_modes(hidden, group)
        assert len(mode) == (2 if len(group) == 1 else 1)
    assert all(row.bit_count() == 3 for row in rows)


if __name__ == '__main__':
    rng = Random(73211)
    instances, private_sets = test_recognizer(rng)
    ranks, assignments, rank_two, tight_ranks = test_signatures(rng)
    test_k4()
    print(f'{instances} saturated incidence graphs, {private_sets} private sets')
    print(f'300 guarded formulas, private deficiencies {dict(sorted(ranks.items()))}')
    print(f'{assignments} boundary assignments, including {rank_two} threshold-two checks')
    print(f'Matching-tight private formulas by rank {dict(sorted(tight_ranks.items()))}')
    print('K4 guard projections, minimality, and all incidence charges passed')
    counts = test_joint(rng)
    print(f'{counts[0]} joint formulas, {counts[1]} exterior assignments, {counts[2]} rejected,'
          f' {counts[3]} formulas mixed, {counts[4]} overlapping')
    test_mixed_reduction()
    print('Seed minimum cuts, overlap inequalities and both mixed copy reductions passed')
    signs = test_signed_terminals(rng)
    print(f'{signs[0]} sign-token matroids, {signs[1]} projected guard assignments,'
          f' {signs[2]} rejected')
