"""Exact spanning-tree colors, marked NAE interpolation and pendant K4 controls."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt, lcm, prod


def determinant(matrix):
    """Fraction-free Bareiss elimination; the empty determinant is one."""
    a = [row[:] for row in matrix]
    n = len(a)
    if not n:
        return 1
    sign = pivot = 1
    for j in range(n-1):
        if a[j][j] == 0:
            i = next((i for i in range(j+1, n) if a[i][j]), None)
            if i is None:
                return 0
            a[j], a[i] = a[i], a[j]
            sign *= -1
        previous, pivot = pivot, a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                a[i][k] = (a[i][k]*pivot - a[i][j]*a[j][k]) // previous
            a[i][j] = 0
    return sign*a[-1][-1]


def minor(n, edges, roots, word=None):
    kept = sorted(set(range(n)) - set(roots))
    pos = {v: i for i, v in enumerate(kept)}
    lap = [[0]*len(kept) for _ in kept]
    for (a, b), weight in edges.items():
        if word is not None and (word >> a ^ word >> b) & 1 == 0:
            continue
        for i, j in ((a, b), (b, a)):
            if i in pos:
                lap[pos[i]][pos[i]] += weight
                if j in pos:
                    lap[pos[i]][pos[j]] -= weight
    return determinant(lap)


def anchored_word_counts(n, edges):
    counts = {w: minor(n, edges, (0,), w) for w in range(0, 1 << n, 2)}
    assert sum(counts.values()) == minor(n, edges, (0,))
    return {w: value for w, value in counts.items() if value}


def triangle_graph(n, base_edges, k):
    rows = []
    for a, b in base_edges:
        start = a
        for stage in range(k):
            tip = n
            n += 1
            end = b if stage == k-1 else n
            n += stage < k-1
            rows.append((start, end, tip))
            start = end
    return n, rows


def graph(rows):
    edge = Counter()
    for row in rows:
        edge.update(tuple(sorted(pair)) for pair in combinations(row, 2))
    return edge


def valid_nae(rows, word):
    return all(len({word >> v & 1 for v in row}) == 2 for row in rows)


def decompositions(n, edges):
    """One copy per edge here; weights multiply without parallel-edge enumeration."""
    for chosen in combinations(edges, n-1):
        adj = defaultdict(list)
        for a, b in chosen:
            adj[a].append(b)
            adj[b].append(a)
        distance = {0: 0}
        queue = [0]
        for a in queue:
            for b in adj[a]:
                if b not in distance:
                    distance[b] = distance[a]+1
                    queue.append(b)
        if len(distance) == n:
            yield distance, prod(edges[e] for e in chosen)


def series(a, b):
    e, o, f = a
    ee, oo, ff = b
    return e*ee + o*oo, e*oo + o*ee, f*(ee+oo) + (e+o)*ff


def parallel(a, b):
    e, o, f = a
    ee, oo, ff = b
    return e*ff + f*ee, o*ff + f*oo, f*ff


def sp_example(k):
    edge = (0, 1, 1)
    triangle = parallel(edge, series(edge, edge))
    unit = triangle
    for _ in range(1, k):
        unit = series(unit, triangle)
    return parallel(unit, series(unit, parallel(unit, series(unit, unit))))


def easy_extension(old, rows, s, t, u, v):
    word = old
    for a, _, tip in rows:
        if not (word >> a & 1):
            word |= 1 << tip
    same = (word >> s ^ word >> t) & 1 == 0
    a, b = (1 ^ (word >> s & 1),)*2 if same else (word >> s & 1, word >> t & 1)
    return word | (a << u) | (b << v)


def marking_controls():
    # Terminal edge parallel to an edge in series with (edge || two-edge path).
    base = ((0, 3), (0, 1), (1, 3), (1, 2), (2, 3))
    old = Counter(tuple(sorted(e)) for e in base)
    distances = Counter()
    for dist, weight in decompositions(4, old):
        distances[dist[3]] += weight
    tau = sum(distances.values())
    assert tau == minor(4, old, (0,))
    # Enumerating paths independently of trees gives the leading coefficient.
    hamilton = sum(all(tuple(sorted(e)) in old for e in zip(order, order[1:]))
                   for order in ((0, 1, 2, 3), (0, 2, 1, 3)))
    assert hamilton == distances[3]

    doubled_k4 = {e: 2 for e in combinations(range(4), 2)}
    local_mark = anchored_word_counts(4, doubled_k4)
    k4_trees = sum(local_mark.values())
    mark_trees = sum(v for w, v in local_mark.items() if w & 7 == 0)
    k4_forests = minor(4, doubled_k4, (0, 1))
    # Both roots have same color; each rooted 2-forest has a unique such coloring.
    mark_forests = sum(minor(4, doubled_k4, (0, 1), w) for w in range(0, 16, 8))
    assert (k4_trees, mark_trees, k4_forests, mark_forests) == (128, 8, 32, 8)

    points = []
    for k in range(1, 5):
        n, rows = triangle_graph(4, base, k)
        h = graph(rows)
        even, odd, forest = sp_example(k)
        ht = even + odd
        assert ht == minor(n, h, (0,))
        assert forest == minor(n, h, (0, 3))
        closed = rows + list(combinations((0, 3, n, n+1), 3))
        joint = graph(closed)
        total = 128*forest + 32*ht
        marked = 8*forest + 8*even
        assert total == minor(n+2, joint, (0,))
        if k == 1:
            # Each physical word gets TREE WEIGHT ON ITS BICHROMATIC SUBGRAPH.
            # This calculation does not use either series-parallel recurrence.
            hwords = anchored_word_counts(n, h)
            assert even == sum(z for w, z in hwords.items() if w >> 3 & 1 == 0)
            mass = anchored_word_counts(n+2, joint)
            assert marked == sum(z for w, z in mass.items() if not ((w >> 3 | w >> n) & 1))
        # Every old terminal assignment lifts to an actual word satisfying all clauses.
        for old_word in range(16):
            assert valid_nae(closed, easy_extension(old_word, rows, 0, 3, n, n+1))
        mark_probability = Q(marked, total)
        recovered_even = (mark_probability*total - 8*forest)/8
        q = Q(-1, 3)**k
        result = tau*(2*recovered_even/ht-1)
        assert result == sum(count*q**j for j, count in distances.items())
        points.append((q, result))

    # Leading coefficient in Lagrange interpolation at four distinct rational points.
    coefficient = sum(y/prod(x-z for z, _ in points if z != x) for x, y in points)
    assert coefficient == hamilton
    return distances, coefficient


def sqrt_fraction(q):
    q = Q(q)
    root = Q(isqrt(q.numerator), isqrt(q.denominator))
    assert root*root == q
    return root


def weighted_stars():
    pairs = tuple(combinations(range(4), 2))
    total_cases = 0
    minima = []
    for roots in ((1, 1, 1, 1, 1, 1), (2, 3, 4, 5, 6, 7), (1, 2, 3, 3, 2, 1)):
        w = {e: Q(z*z) for e, z in zip(pairs, roots)}
        opposite = (w[0,1]*w[2,3], w[0,2]*w[1,3], w[0,3]*w[1,2])
        G = sum(sqrt_fraction(a/b) + sqrt_fraction(b/a) for a, b in combinations(opposite, 2))
        sharp = 2/(2+G)
        equality = tuple(1/sqrt_fraction(prod(w[e] for e in pairs if i in e)) for i in range(4))
        choices = list(product((1, 2), repeat=4)) + [equality]
        for x in choices:
            edges = {(i,j): weight*x[i]*x[j] for (i,j), weight in w.items()}
            distances = list(decompositions(4, edges))
            assert len(distances) == 16
            # In a four-vertex tree, one color class has size one exactly for a star.
            star = sum(weight for dist, weight in distances
                       if sum(d % 2 for d in dist.values()) in (1, 3))
            mass = sum(weight for _, weight in distances)
            # Check each word, and its conditional law after fixing two vertex colors.
            # Clearing denominators scales all trees equally.
            denom = lcm(*(value.denominator for value in edges.values()))
            integers = {e: int(denom * value) for e, value in edges.items()}
            minors = anchored_word_counts(4, integers)
            exact = Counter()
            for dist, weight in distances:
                exact[sum((d % 2) << v for v, d in dist.items())] += weight
            assert {w: Q(z, sum(minors.values())) for w, z in minors.items()} == {
                w: z/mass for w, z in exact.items()}
            for evidence in range(4):
                matches = [w for w in exact if (w >> 1) & 3 == evidence]
                assert all(exact[w]/sum(exact[v] for v in matches)
                           == Q(minors[w], sum(minors[v] for v in matches)) for w in matches)
            current = (edges[0,1]*edges[2,3], edges[0,2]*edges[1,3], edges[0,3]*edges[1,2])
            assert all(a*current[0] == opposite[0]*b for a, b in zip(opposite, current))
            assert star / mass >= sharp
            assert (star/mass == sharp) == all(
                x[i]/equality[i] == x[0]/equality[0] for i in range(4))
            total_cases += 1
        minima.append(sharp)
    return total_cases, minima


def pendant_control():
    blocks = [list(combinations((0, 1+3*j, 2+3*j, 3+3*j), 3)) for j in range(3)]
    rows = sum(blocks, [])
    mass = anchored_word_counts(10, graph(rows))
    loss = Counter()
    for word, count in mass.items():
        rejected = sum(not valid_nae([row], word) for row in rows)
        loss[rejected] += count
    total = sum(mass.values())
    for i in range(4):
        assert Q(loss[i], total) == Q(comb(3, i)*3**(3-i), 4**3)
    for root in (0, 1):
        out = root
        for j in range(3):
            out |= (1-root) << (1+3*j) | (1-root) << (2+3*j) | root << (3+3*j)
        assert valid_nae(rows, out)
    return Q(loss[0], total)



def tree_distances(n, edges, t):
    """Finite enumeration by omitted edges, also efficient on short subdivisions."""
    trees = {}
    all_edges = (1 << len(edges)) - 1
    for missing in combinations(range(len(edges)), len(edges)-n+1):
        mask = all_edges ^ sum(1 << i for i in missing)
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                adj[u].append(v)
                adj[v].append(u)
        distance = {0: 0}
        frontier = [0]
        for u in frontier:
            for v in adj[u]:
                if v not in distance:
                    distance[v] = distance[u]+1
                    frontier.append(v)
        if len(distance) == n:
            trees[mask] = distance[t]
    return trees


def subdivide(n, base, length):
    paths = []
    edges = []
    for u, v in base:
        internal = list(range(n, n+length-1))
        n += length-1
        start = len(edges)
        edges.extend(zip([u]+internal, internal+[v]))
        paths.append(tuple(range(start, len(edges))))
    return n, edges, paths


def tilted_series(a, b):
    trees, forest, z = a
    other, other_forest, other_z = b
    return trees*other, trees*other_forest + forest*other, z*other_z


def tilted_parallel(a, b):
    trees, forest, z = a
    other, other_forest, other_z = b
    return (trees*other_forest + forest*other, forest*other_forest,
            z*other_forest + forest*other_z)


def tilted_sp_control():
    # Independently enumerate raw trees for the physical pendant-free network.
    base = [(0, 3), (0, 1), (1, 3), (1, 2), (2, 3)]
    for length in (1, 2, 3):
        n, edges, paths = subdivide(4, base, length)
        direct = tree_distances(n, edges, 3)
        segment = (1, 1, 2)
        for _ in range(length-1):
            segment = tilted_series(segment, (1, 1, 2))
        assert segment == (1, length, 2**length)
        e = segment
        triple = tilted_parallel(e, tilted_series(e, tilted_parallel(e, tilted_series(e, e))))
        assert triple == (len(direct), minor(n, Counter(edges), (0, 3)),
                          sum(2**d for d in direct.values()))
        totals = Counter()
        projected = tree_distances(4, base, 3)
        for mask, d in direct.items():
            original = sum(all(mask >> j & 1 for j in path) << i for i, path in enumerate(paths))
            totals[original] += 1
            assert d == length*projected[original]
            assert all(sum(not (mask >> j & 1) for j in path) <= 1 for path in paths)
        assert totals == {g: length**(len(base)-4+1) for g in projected}

    # Replacing each subdivision segment by one proper unsigned NAE triangle
    # realizes the same positive tilt directly on a clause comparison graph.
    triangular_base = [(0, 1), (1, 2), (0, 2)]
    old_trees = tree_distances(3, triangular_base, 2)
    for length in (1, 2):
        n, clauses = triangle_graph(3, triangular_base, length)
        physical = list(graph(clauses))
        # Each set of L triangle clauses belongs to one original edge.
        groups = [[tuple(physical.index(tuple(sorted(pair))) for pair in combinations(row, 2))
                   for row in clauses[i*length:(i+1)*length]] for i in range(3)]
        by_base = Counter()
        for mask, d in tree_distances(n, physical, 2).items():
            old = sum(all(sum((mask >> e) & 1 for e in triangle) == 2 for triangle in group) << i
                      for i, group in enumerate(groups))
            by_base[old] += 2**d
        common = (3**length)**2 * (2*length*3**(length-1))
        assert by_base == {mask: common * Q(8, 3)**(length*d) for mask, d in old_trees.items()}

    k4 = list(combinations(range(4), 2))
    trees = tree_distances(4, k4, 1)
    left = ((0, 1, 2), (1, 4, 5))
    right = ((0, 1, 5), (1, 2, 4))
    assert Counter(sum(left, ())) == Counter(sum(right, ()))
    distance_sums = [sum(trees[sum(1 << i for i in term)] for term in pair)
                     for pair in (left, right)]
    assert distance_sums == [4, 3]
    return distance_sums


def ladder(r):
    a = lambda j: 1+2*j
    b = lambda j: 2+2*j
    t = 2*r+1
    rungs = [(a(j), b(j)) for j in range(r)]
    cuts = [[(0, a(0)), (0, b(0))]]
    cuts.extend([[(a(j), a(j+1)), (b(j), b(j+1))] for j in range(r-1)])
    cuts.append([(a(r-1), t), (b(r-1), t)])
    edges = rungs + sum(cuts, [])
    paths = []
    for side in (0, 1):
        path = rungs + [cut[(side+j) & 1] for j, cut in enumerate(cuts)]
        paths.append(sum(1 << edges.index(edge) for edge in path))
    return t+1, edges, paths


def tilted_ladder_control():
    certificates = []
    for r in range(1, 6):
        n, edges, modes = ladder(r)
        trees = tree_distances(n, edges, n-1)
        hist = Counter(trees.values())
        assert set(modes) == {mask for mask, d in trees.items() if d == n-1}
        assert (modes[0] ^ modes[1]).bit_count() == 2*(r+1)
        length = 2*len(edges)
        z = sum(count * 2**(length*d) for d, count in hist.items())
        good = 2*2**(length*(n-1))
        p_buffer = Q(z-good, z)
        assert p_buffer/(1-p_buffer) <= Q(len(trees)-2, 2*2**length)
        assert p_buffer < Q(1, 2**len(edges))
        certificates.append((r, len(trees), hist[n-1], p_buffer))

    r, length = 2, 3
    n, edges, modes = ladder(r)
    phys_n, physical, paths = subdivide(n, edges, length)
    direct = tree_distances(phys_n, physical, n-1)
    total = sum(2**d for d in direct.values())
    top = length*(n-1)
    exact_modes = []
    for mode in modes:
        omitted_from = [path for i, path in enumerate(paths) if not mode >> i & 1]
        assert len(omitted_from) == r+1
        # Picking independent uniform omitted positions gives precisely this support.
        masks = {(1 << len(physical))-1 ^ sum(1 << i for i in omitted)
                 for omitted in product(*omitted_from)}
        assert len(masks) == length**(r+1)
        assert all(direct[m] == top for m in masks)
        exact_modes.append(masks)
    plus, minus = exact_modes
    buffer = direct.keys() - (plus | minus)
    assert all(direct[m] < top for m in buffer)
    assert {(a ^ b).bit_count() for a in plus for b in minus} == {2*(r+1)}
    pb = Q(sum(2**direct[m] for m in buffer), total)
    # TV between the explicit two-phase/omissions law and the exact tilted law.
    proposal_mass = Q(1, 2*length**(r+1))
    tv = sum(abs(Q(2**d, total) - (0 if m in buffer else proposal_mass))
             for m, d in direct.items())/2
    assert tv == pb
    # In the uniform one-edge-exchange Metropolis proposal each candidate pair
    # has probability 1/(tree size * number of omitted edges).
    proposals = (phys_n-1)*(len(physical)-phys_n+1)
    flow_numerator = sum(min(2**top, 2**direct[b]) for m in plus | minus
                         for b in buffer if (m ^ b).bit_count() == 2)
    flow = Q(flow_numerator, total*proposals)
    variance = 1-pb
    assert 0 < flow <= pb and flow/variance <= pb/(1-pb)
    return certificates, len(direct), pb, flow/variance


def signed_partition_control():
    """Compare individual determinant summands with the cycle sign-count formula."""
    inspected = 0
    for fugacity in (2, 3):
        for n in (4, 6, 8):
            signed_total = absolute_total = 0
            for spins in product((-1, 1), repeat=n):
                weights = {(i, (i + 1) % n): 1 + fugacity * spins[i] * spins[(i + 1) % n]
                           for i in range(n)}
                term = minor(n, weights, [0]) * spins[0] * spins[n // 2]
                signed_total += term
                absolute_total += abs(term)
                inspected += 1
            assert Q(signed_total, 1 << n) == n * fugacity ** (n // 2)
            negative_rate = Q(fugacity - 1, 2 * fugacity)
            deviation = sum(comb(n, k) * negative_rate**k * (1 - negative_rate)**(n - k)
                            * abs(k - n * negative_rate) for k in range(0, n + 1, 2))
            expected_absolute = Q(4 * fugacity ** (n + 1), fugacity**2 - 1) * deviation
            assert Q(absolute_total, 1 << n) == expected_absolute
        triangle = []
        for a, b in product((-1, 1), repeat=2):
            triangle.append(minor(3, {(0, 1): 1 + fugacity * a, (0, 2): 1 + fugacity * b,
                                      (1, 2): 1 + fugacity * a * b}, [0]))
        assert sum(triangle) == 12
        assert Q(sum(map(abs, triangle)), 12) == Q(fugacity**2 + 2 * fugacity - 1, 2)
    return inspected


if __name__ == '__main__':
    histogram, coefficient = marking_controls()
    cases, bounds = weighted_stars()
    passing = pendant_control()
    print(f'Base distance counts {dict(sorted(histogram.items()))}; recovered Hamilton paths {coefficient}.')
    print(f'{cases} weighted K4 trials over 16 trees each; sharp star probabilities {bounds}.')
    print(f'Three pendant K4 blocks have exact all-pass probability {passing}.')
    obstruction = tilted_sp_control()
    ladder_cases, physical_count, short_mass, rayleigh = tilted_ladder_control()
    print(f'Fixed-lambda K4 distance sums {obstruction}; two Hamilton modes for '
          f'{[(r, count) for r, count, _, _ in ladder_cases]} (rungs, tree count).')
    print(f'Physical ladder: {physical_count} trees, buffer mass = omission-law TV = {short_mass}, '
          f'one-edge Rayleigh quotient {rayleigh}.')
    print("Signed cycle determinants compared to the exact absolute moments:", signed_partition_control())
