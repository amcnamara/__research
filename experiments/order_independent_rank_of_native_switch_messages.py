"""Controls for order-independent bounds on the projected native Gram rank."""

from collections import deque
from itertools import combinations, product
from random import Random

from compressing_native_right_extension_messages import (
    compress, edge, future_flips, project, reduce_equations
)


def number_rank(rows):
    return len(reduce_equations((x, 0) for x in rows))


def prefix_profile(guards, n_right, selected):
    remaining = [guard for i, guard in enumerate(guards) if i not in selected]
    flips = future_flips(remaining, n_right)
    expanded = []
    for bits in product(range(2), repeat=len(selected)):
        active = [row for i, bit in zip(selected, bits) for row in guards[i][bit]]
        system = reduce_equations(active)
        if system is not None:
            scale, normalized = project(system, flips)
            expanded.append((normalized, bits, scale))
    return len(compress(expanded)), len(expanded)


def subsets(size):
    for k in range(size+1):
        yield from combinations(range(size), k)


def check_optional():
    edges = [edge(u, v) for u, v in combinations(range(4), 2)]
    guards = [((), (row,)) for row in edges]
    max_width = 0
    for selected in subsets(len(edges)):
        past = [row for i, (row, _) in enumerate(edges) if i in selected]
        future = [row for i, (row, _) in enumerate(edges) if i not in selected]
        dim = number_rank(past) + number_rank(future) - number_rank(past + future)
        width, _ = prefix_profile(guards, 4, selected)
        assert width == 2**dim
        max_width = max(max_width, width)
    return 1 << len(edges), max_width


def make_checks():
    # H is an edge, with two guards per vertex. Nonzero syndrome tests signed
    # patterns as well as the homogeneous case. Each check has three positions.
    return [((0, 2, 3), 1), ((1, 2, 3), 0),
            ((2, 0, 1), 0), ((3, 0, 1), 1)]


def cycle_forbidden_patterns(checks):
    guards = [[[], []] for _ in range(4)]
    cycles = []
    fresh = 0
    for indices, target in checks:
        k = len(indices)
        block_cycles = []
        for pattern in product(range(2), repeat=k):
            if sum(pattern) % 2 == target:
                continue
            rows = [edge(fresh+j, fresh+(j+1) % k, int(j == k-1)) for j in range(k)]
            for guard, value, row in zip(indices, pattern, rows):
                guards[guard][value].append(row)
            block_cycles.append((pattern, rows))
            fresh += k
        cycles.append(block_cycles)
    return [tuple(map(tuple, g)) for g in guards], fresh, cycles


def check_coupled_parities():
    checks = make_checks()
    guards, sites, cycles = cycle_forbidden_patterns(checks)
    planted, = [bits for bits in product(range(2), repeat=4)
                if all(sum(bits[i] for i in indices) % 2 == target
                       for indices, target in checks)]
    max_width = probes = 0
    for selected in subsets(4):
        internal = [sum(1 << i for i in indices) for indices, _ in checks
                    if all(i in selected for i in indices)]
        width, feasible = prefix_profile(guards, sites, selected)
        assert width == feasible == 2**(len(selected)-number_rank(internal))
        max_width = max(max_width, width)
        for ci, (indices, _) in enumerate(checks):
            past = [j for j, i in enumerate(indices) if i in selected]
            if not 0 < len(past) < len(indices):
                continue
            for pattern, rows in cycles[ci]:
                character = 0
                for j in past:
                    character ^= rows[j][0]
                future = reduce_equations((row, 0) for j, (row, _) in enumerate(rows)
                                          if j not in past)
                assert character and len(reduce_equations(future + ((character, 0),))) == len(future)
                for bits in product(range(2), repeat=len(past)):
                    active = [(rows[j][0], 0) for j, b in zip(past, bits) if pattern[j] == b]
                    visible = number_rank([r for r, _ in active] + [character]) == len(active)
                    assert visible == all(b == pattern[j] for j, b in zip(past, bits))
                    probes += 1
    full, _ = prefix_profile(guards, sites, tuple(range(4)))
    assert full == 1
    loss_checks = 0
    for (indices, _), block_cycles in zip(checks, cycles):
        for pattern, rows in block_cycles:
            active = [b == planted[i] for i, b in zip(indices, pattern)]
            k = len(indices)
            local, *_ = [word for word in product(range(2), repeat=k)
                         if all(not a or word[j] ^ word[(j+1) % k] == rows[j][1]
                                for j, a in enumerate(active))]
            for j, ((_, sign), a) in enumerate(zip(rows, active)):
                first, second = local[j], local[(j+1) % k] ^ sign
                orientation = int(not a and first == second and first == 1)
                assert a + (first ^ orientation) + (second ^ orientation) != 2
                loss_checks += 1
    return max_width, probes, loss_checks, planted


def lps_six(q):
    """Cayley generators from the six norm-five quaternions with scalar one."""
    sqrt_minus_one = next(x for x in range(q) if x*x % q == q-1)
    generators = []
    for coord in range(3):
        for sign in (-2, 2):
            vec = [0, 0, 0]
            vec[coord] = sign
            i, j, k = vec
            generators.append((1+sqrt_minus_one*i, j+sqrt_minus_one*k,
                               -j+sqrt_minus_one*k, 1-sqrt_minus_one*i))

    def multiply(left, right):
        a,b,c,d = left
        u,v,w,x = right
        unscaled = [(a*u+b*w) % q, (a*v+b*x) % q, (c*u+d*w) % q, (c*v+d*x) % q]
        inv = pow(next(t for t in unscaled if t), -1, q)
        return tuple(t*inv % q for t in unscaled)

    identity = (1, 0, 0, 1)
    indices = {identity: 0}
    vertices = [identity]
    graph = []
    for matrix in vertices:
        neighbors = []
        for gen in generators:
            product_matrix = multiply(gen, matrix)
            if product_matrix not in indices:
                indices[product_matrix] = len(vertices)
                vertices.append(product_matrix)
            neighbors.append(indices[product_matrix])
        graph.append(neighbors)
    assert all(len(set(nbrs)) == 6 and u not in nbrs for u, nbrs in enumerate(graph))
    return graph


def girth_transitive(graph):
    depth = [-1] * len(graph)
    parent = [-1] * len(graph)
    depth[0] = 0
    pending = deque([0])
    shortest = len(graph) + 1
    while pending:
        v = pending.popleft()
        for w in graph[v]:
            if depth[w] < 0:
                depth[w] = depth[v]+1
                parent[w] = v
                pending.append(w)
            elif w != parent[v] and v != parent[w]:
                shortest = min(shortest, 1+depth[v]+depth[w])
    return shortest


def edge_stats(n, edges):
    parent = list(range(n))
    size = [1] * n
    used = set()

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    rank = 0
    for u, v in edges:
        used.update((u, v))
        a, b = find(u), find(v)
        if a != b:
            if size[a] < size[b]:
                a, b = b, a
            parent[b] = a
            size[a] += size[b]
            rank += 1
    return rank, used, {find(v) for v in used}


def lps_control():
    q = 13
    graph = lps_six(q)
    n = len(graph)
    assert n == q*(q*q-1)
    g = girth_transitive(graph)
    edges = [(v,w) for v, nbrs in enumerate(graph) for w in nbrs if v < w]
    assert len(edges) == 3*n and 5**g >= q*q
    middle = len(edges)//2
    rng = Random(104729)
    dimensions = []
    for _ in range(4):
        rank_p, touched_p, comp_p = edge_stats(n, edges[:middle])
        rank_f, touched_f, comp_f = edge_stats(n, edges[middle:])
        b = len(touched_p & touched_f)
        dim = rank_p+rank_f-n+1
        assert dim == b+1-len(comp_p)-len(comp_f)
        assert 6*g*dim >= g*b+6*g-12*n
        assert dim > n//10
        dimensions.append(dim)
        rng.shuffle(edges)
    return n, g, dimensions


if __name__ == '__main__':
    cuts, max_optional = check_optional()
    width, probes, raw, planted = check_coupled_parities()
    n, g, lps = lps_control()
    print(f'{cuts} K4 edge cuts, actual projected rank = 2^intersection, maximum {max_optional}')
    print(f'Four-guard invertible system: all 16 cuts, max rank {width}, final support {planted}')
    print(f'{probes} private-cycle selector tests, {raw} raw planted block tests')
    print(f'X^(5,13): {n} right sites, girth {g}, four balanced-cut log2 ranks {lps}')
