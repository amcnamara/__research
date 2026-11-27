"""Exact native projection-CSP controls for uniform forest proposals."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb


def path_constraints(height, width):
    """Return the two projections to each private binary verifier sink."""
    n = height*width
    permutations4 = list(permutations(range(4)))
    names = [permutations4[(5 + 7*v) % 24] for v in range(n)]
    horizontal = list(range(n))
    vertical = [r*width + c for c in range(width) for r in range(height)]
    edges = []
    for k, path in enumerate((horizontal, vertical)):
        for i, (u, v) in enumerate(zip(path, path[1:])):
            # Signs and permutations vary independently of the numerical label order.
            left_sign = (i + k) % 2
            right_sign = ((i//2) + v) % 2
            left = tuple(((x >> k) & 1) ^ left_sign for x in names[u])
            right = tuple(((x >> k) & 1) ^ right_sign for x in names[v])
            edges.append((u, v, left, right))
    return n, edges


def contracted_tables(edges):
    tables = []
    for u, v, left, right in edges:
        allowed = {(a, b) for a, b in product(range(4), repeat=2)
                   if left[a] == right[b]}
        assert len(allowed) == 8
        for label in range(4):
            assert sum(a == label for a, _ in allowed) == 2
            assert sum(b == label for _, b in allowed) == 2
        tables.append((u, v, allowed))
    return tables


def observable_partition(allowed):
    """Group labels with identical rows, using only the residual allowed pairs."""
    fibers = defaultdict(list)
    for a in range(4):
        key = tuple(b for b in range(4) if (a, b) in allowed)
        fibers[key].append(a)
    classes = tuple(sorted(tuple(fiber) for fiber in fibers.values()))
    assert tuple(map(len, classes)) == (2, 2)
    return classes


def recover_coordinates(n, tables):
    partitions = [set() for _ in range(n)]
    parity_edges = []
    for u, v, allowed in tables:
        p = observable_partition(allowed)
        q = observable_partition({(b, a) for a, b in allowed})
        offsets = {int(a in p[1]) ^ int(b in q[1]) for a, b in allowed}
        assert len(offsets) == 1
        partitions[u].add(p)
        partitions[v].add(q)
        parity_edges.append(((u, p), (v, q), offsets.pop()))
    for axes in partitions:
        assert len(axes) == 2
        p, q = axes
        assert len({(a in p[1], a in q[1]) for a in range(4)}) == 4

    graph = defaultdict(list)
    for u, v, offset in parity_edges:
        graph[u].append((v, offset))
        graph[v].append((u, offset))
    components = {}
    signs = {}
    roots = []
    for root in graph:
        if root in components:
            continue
        index = len(roots)
        roots.append(root)
        signs[root] = 0
        components[root] = index
        stack = [root]
        while stack:
            u = stack.pop()
            for v, offset in graph[u]:
                if v in components:
                    assert components[v] == index and signs[v] == signs[u] ^ offset
                else:
                    components[v] = index
                    signs[v] = signs[u] ^ offset
                    stack.append(v)
    assert len(roots) == 2
    witnesses = set()
    for bits in product((0, 1), repeat=2):
        word = []
        for v, axes in enumerate(partitions):
            choices = [a for a in range(4) if all(
                int(a in p[1]) == bits[components[v, p]] ^ signs[v, p] for p in axes)]
            assert len(choices) == 1
            word.append(choices[0])
        witnesses.add(tuple(word))
    return witnesses, roots, parity_edges


def forests(n, tables):
    # Parallel residual constraints on a common pair already form a 2-cycle.
    for size in range(n):
        for subset in combinations(range(len(tables)), size):
            components = list(range(n))
            for i in subset:
                u, v, _ = tables[i]
                old, new = components[u], components[v]
                if old == new:
                    break
                components = [new if x == old else x for x in components]
            else:
                yield sum(1 << i for i in subset), size


def raw_score(endpoints, sinks):
    return sum((a != s) + (b != s) for (a, b), s in zip(endpoints, sinks))


def check_raw_scores(endpoints, residual_loss):
    """Enumerate the raw verifier with every binary sink independently assigned."""
    counts = Counter()
    for sinks in product((0, 1), repeat=len(endpoints)):
        score = raw_score(endpoints, sinks)
        counts[score] += 1
    assert min(counts) == residual_loss
    same = len(endpoints)-residual_loss
    assert counts == {
        residual_loss + 2*j: 2**residual_loss * comb(same, j) for j in range(same+1)}
    return sum(counts.values())


def check_grid(height, width, enumerate_sinks):
    n, edges = path_constraints(height, width)
    tables = contracted_tables(edges)
    reconstructed, roots, parity_edges = recover_coordinates(n, tables)
    signatures = set()
    direct_solutions = set()
    errors = Counter()
    raw_checks = 0
    for word in product(range(4), repeat=n):
        endpoint_values = [(left[word[u]], right[word[v]]) for u, v, left, right in edges]
        error = sum(1 << i for i, (a, b) in enumerate(endpoint_values) if a != b)
        assert error == sum(1 << i for i, (u, v, allowed) in enumerate(tables)
                            if (word[u], word[v]) not in allowed)
        # Assigning each sink its left endpoint projection realizes the residual score.
        assert raw_score(endpoint_values, [a for a, _ in endpoint_values]) == error.bit_count()
        recovered = sum(1 << i for i, ((u, p), (v, q), shift) in enumerate(parity_edges)
                        if int(word[u] in p[1]) ^ int(word[v] in q[1]) ^ shift)
        assert recovered == error
        root_bits = tuple(int(word[v] in p[1]) for v, p in roots)
        signatures.add((root_bits, error))
        errors[error] += 1
        if not error:
            direct_solutions.add(word)
        if enumerate_sinks:
            raw_checks += check_raw_scores(endpoint_values, error.bit_count())
    assert direct_solutions == reconstructed
    assert len(signatures) == 4**n
    assert len(errors) == 2**len(edges) and set(errors.values()) == {4}

    forest_count = tree_count = 0
    for required, s in forests(n, tables):
        losses = Counter()
        for error, mass in errors.items():
            if not error & required:
                losses[error.bit_count()] += mass
        free = len(edges)-s
        assert sum(losses.values()) == 2**(2*n-s)
        assert losses == {j: 4*comb(free, j) for j in range(free+1)}
        forest_count += 1
        tree_count += s == n-1
    return n, len(signatures), raw_checks, forest_count, tree_count


if __name__ == "__main__":
    for height, width in ((2, 2), (2, 3)):
        result = check_grid(height, width, enumerate_sinks=(width == 2))
        print("Roots, source words, raw labelings, forests, spanning trees:", *result)
