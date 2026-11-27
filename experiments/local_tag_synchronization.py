"""Exact finite tests of noisy synchronization on XORs of local one-hot tags."""

from itertools import permutations
from math import comb
from random import Random


def paley_graph():
    n = 17
    squares = {j*j % n for j in range(1, n)}
    return [tuple(sorted((u+j) % n for j in squares)) for u in range(n)]


def tag_layout(graph):
    local = [sum(1 << v for v in (u, *neighborhood))
             for u, neighborhood in enumerate(graph)]
    edges = [(u, v) for u, neighbors in enumerate(graph) for v in neighbors if u < v]
    scopes = local + [local[u] | local[v] for u, v in edges]
    return local, edges, scopes


def tag_xor(words, scopes):
    fields = [set() for _ in scopes]
    for word in words:
        for field, scope in zip(fields, scopes):
            field.symmetric_difference_update([word & scope])
    return fields


def field_distance(first, second):
    return sum(len(a ^ b) for a, b in zip(first, second))


def learn_permutations(fields, local, edges, r):
    n = len(local)
    patterns = []
    for u in range(n):
        vals = sorted(fields[u])
        if len(vals) != r:
            slots = [i for i in range(n) if (local[u] >> i) & 1]
            vals = [sum(((j >> p) & 1) << bit for p, bit in enumerate(slots))
                    for j in range(r)]
        patterns.append(vals)
    adj = [[] for _ in range(n*r)]
    for i, (u, v) in enumerate(edges):
        assignments = fields[n+i]
        pairs = {(p & local[u], p & local[v]) for p in assignments}
        if (len(pairs) == r and {p for p, _ in pairs} == set(patterns[u])
                and {q for _, q in pairs} == set(patterns[v])):
            matching = [(patterns[u].index(p), patterns[v].index(q)) for p, q in pairs]
        else:
            matching = list(zip(range(r), range(r)))
        for a, b in matching:
            adj[u*r+a].append(v*r+b)
            adj[v*r+b].append(u*r+a)
    return patterns, adj


def binomial_projection(adj, t, cut):
    """Return (2D)^t times the binomial filter of the lazy walk, using integers."""
    size = len(adj)
    d = len(adj[0])
    coeff = [sum(comb(t, j)*comb(t-j, k-j)*(-1)**(k-j) for j in range(cut, k+1))
             for k in range(t+1)]
    matrix = [[int(i == j)*coeff[t] for j in range(size)] for i in range(size)]
    for k in reversed(range(t)):
        nxt = []
        for u in range(size):
            row = [d*x for x in matrix[u]]
            for v in adj[u]:
                row = [x+y for x, y in zip(row, matrix[v])]
            row[u] += coeff[k]*(2*d)**(t-k)
            nxt.append(row)
        matrix = nxt
    assert all(sum(row) == (2*d)**t for row in matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(size) for j in range(i))
    return matrix


def decode(fields, local, edges, r, t=36, cut=31):
    patterns, adj = learn_permutations(fields, local, edges, r)
    mat = binomial_projection(adj, t, cut)
    n = len(local)
    norm = [sum(x*x for x in row) for row in mat]
    distances = [[norm[a] + norm[b] - 2*sum(x*y for x, y in zip(mat[a], mat[b]))
                  for b in range(n*r)] for a in range(n*r)]
    orders = list(permutations(range(r)))
    tuples = []
    for anchor in range(n):
        words = [0]*r
        for u in range(n):
            best = min(orders, key=lambda p: sum(distances[anchor*r+i][u*r+j]
                                                 for i, j in enumerate(p)))
            for i, j in enumerate(best):
                words[i] |= patterns[u][j] & (1 << u)
        tuples.append(tuple(words))
    return tuples


def matching_errors(candidates, words):
    return [min(max((x ^ y).bit_count() for x, y in zip(tup, q))
                for q in permutations(words)) for tup in candidates]


def source_words(n, local, edges):
    # Choose a reproducible input with a nontrivial feasible transposition on
    # at least one edge. Its two substituted union-patterns must be honest bit patterns.
    rng = Random(90017)
    while True:
        words = tuple(rng.randrange(1 << n) for _ in range(4))
        if min((x ^ y).bit_count() for i, x in enumerate(words) for y in words[:i]) < 6:
            continue
        if any(len({w & s for w in words}) != 4 for s in local):
            continue
        for idx, (u, v) in enumerate(edges):
            overlap = local[u] & local[v]
            for i, x in enumerate(words):
                for y in words[:i]:
                    if not (x ^ y) & overlap:
                        return words, (idx, u, v, x, y)


def main():
    graph = paley_graph()
    local, edges, scopes = tag_layout(graph)
    n, d = len(graph), len(graph[0])
    # A^2=8I+3A+4(J-I-A) verifies nontrivial eigenvalues (-1±sqrt(17))/2.
    for u in range(n):
        for v in range(n):
            count = len(set(graph[u]) & set(graph[v]))
            assert count == (8 if u == v else 3 if v in graph[u] else 4)
    words, (idx, u, v, x, y) = source_words(n, local, edges)
    honest = tag_xor(words, scopes)
    fields = [field.copy() for field in honest]
    # Exchange the endpoint names on one edge, preserving a valid bijection.
    old = {x & scopes[n+idx], y & scopes[n+idx]}
    swapped = {(x & local[u]) | (y & local[v]), (y & local[u]) | (x & local[v])}
    assert len(old | swapped) == 4
    fields[n+idx].symmetric_difference_update(old | swapped)
    badcenter = next(i for i in range(n) if i not in (u, v))
    fields[badcenter].pop()
    other = next(i for i, edge in enumerate(edges)
                 if i != idx and badcenter not in edge)
    fields[n+other].pop()
    assert field_distance(honest, fields) == 6
    # The corrupted edge still gives a valid permutation, unlike the malformed edge.
    errors = matching_errors(decode(fields, local, edges, 4), words)
    assert min(errors) <= 1 and sum(e <= 1 for e in errors) >= n-2
    lengths = [sum(1 << scope.bit_count() for scope in scopes), len(scopes)]

    xor_two = tag_xor(words[:2], scopes)
    assert tag_xor((*words[:2], words[2], words[2]), scopes) == xor_two
    costs = []
    for i in range(n):
        noisy = tag_xor((*words[:2], words[2], words[2] ^ (1 << i)), scopes)
        delta = field_distance(noisy, xor_two)
        assert delta == 2*sum((scope >> i) & 1 for scope in scopes)
        assert delta <= 2*(d+1)**2
        costs.append(delta)
    pair_errors = matching_errors(decode(xor_two, local, edges, 2), words[:2])
    assert pair_errors == [0]*n
    print("centers, degree, edges, tag bits and fields", n, d, len(edges), *lengths)
    print("six corrupted tag bits, optimal four-word errors by anchor", errors)
    print("two exactly cancelled tags, exact two-word anchor decodes", pair_errors.count(0))
    print("single-bit near-pair cancellation costs and Lipschitz bound", sorted(set(costs)),
          2*(d+1)**2)


if __name__ == "__main__":
    main()
