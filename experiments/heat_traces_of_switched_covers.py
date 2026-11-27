"""Compare exact signed port-walk traces to low-order marginals."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product


N, D, BITS = 3, 3, 3
SETTINGS = list(product(range(2), repeat=BITS))


def options(u):
    # One scaffold stub per endpoint of 01, a fixed hold at vertex 2.
    yield u, D, None  # lazy half in units of 1/(2D)
    if u < 2:
        yield 1-u, 1, (2, 0)
        yield 1-u, -1, (2, 1)
    else:
        yield u, 1, None
    # Native triangle has two incident ports per vertex. Opposite-pole
    # edges 01 and 12 share their guard, forcing consistent repeated reads.
    for j, k, guard, value, sign in [(0, 1, 0, 0, -1), (1, 2, 0, 1, 1),
                                     (2, 0, 1, 1, -1)]:
        if u in (j, k):
            yield j+k-u, sign, (guard, value)
            yield u, 1, (guard, 1-value)


def step_matrix(a):
    rows = [[0]*N for _ in range(N)]
    for u in range(N):
        for v, weight, condition in options(u):
            if condition is None or a[condition[0]] == condition[1]:
                rows[u][v] += weight
    assert rows == [list(column) for column in zip(*rows)]
    return rows


def traces(a, limit):
    step = step_matrix(a)
    mat = [[int(i == j) for j in range(N)] for i in range(N)]
    result = []
    for t in range(1, limit+1):
        mat = [[sum(mat[i][h]*step[h][j] for h in range(N))
                for j in range(N)] for i in range(N)]
        result.append(F(sum(mat[i][i] for i in range(N)), (2*D)**t))
    return result


def signed_polynomial(t):
    coeff = Counter()
    for root in range(N):
        current = {(root, ()): 1}
        for _ in range(t):
            new = defaultdict(int)
            for (u, mask), count in current.items():
                for v, weight, literal in options(u):
                    need = dict(mask)
                    if literal is not None:
                        bit, val = literal
                        if bit in need and need[bit] != val:
                            continue
                        need[bit] = val
                    new[v, tuple(sorted(need.items()))] += weight*count
            current = new
        for (end, mask), weight in current.items():
            if end == root:
                coeff[mask] += weight
    return {mask: F(weight, (2*D)**t) for mask, weight in coeff.items() if weight}


def expected(poly, law):
    total = sum(law.values())
    return sum(weight * F(sum(p for a, p in law.items()
                             if all(a[b] == v for b, v in mask)), total)
               for mask, weight in poly.items())


def local_trace_control():
    # Each of eight native rings is the unique all-active ring of one left
    # word. Its edge signs have negative product, so no word splits the cover.
    # Recover short right boundary moments independently from shortest chains.
    length = 8
    words = list(product(range(2), repeat=3))
    sites = length * len(words)
    mask_limit = (1 << length) - 1
    chains = {}
    for mask in range(1 << length):
        boundary = mask ^ ((mask << 1) & mask_limit) ^ (mask >> (length-1))
        if boundary not in chains or mask.bit_count() < chains[boundary].bit_count():
            chains[boundary] = mask
    closed = negative = 0
    for left in words:
        active = []
        preferred = []
        for required in words:
            bits = [left[j % 3] == required[j % 3] for j in range(length)]
            active.append(bits)
            # Under the preferred equation an inactive move has opposite sign.
            preferred.append(sum(int((j == 0) ^ (not bits[j])) << j
                                 for j in range(length)))
        assert sum(all(bits) for bits in active) == 1
        for start in range(sites):
            def visit(u, depth, native_sign, scaffold_boundary):
                nonlocal closed, negative
                if depth and u == start:
                    scaffold_sign = 0
                    for r, mask in enumerate(preferred):
                        boundary = (scaffold_boundary >> (r*length)) & mask_limit
                        path = chains[boundary]
                        assert path.bit_count() <= depth
                        scaffold_sign ^= (mask & path).bit_count() % 2
                    assert native_sign == scaffold_sign
                    closed += 1
                    negative += native_sign
                if depth == 3:
                    return
                ring, j = divmod(u, length)
                visit(u, depth+1, native_sign, scaffold_boundary)
                for step in (-1, 1):
                    v = (u+step) % sites
                    visit(v, depth+1, native_sign, scaffold_boundary ^ (1 << u) ^ (1 << v))
                    edge = (j-1 if step < 0 else j) % length
                    move = active[ring][edge]
                    v = ring*length + (j+step) % length if move else u
                    visit(v, depth+1, native_sign ^ (move and edge == 0), scaffold_boundary)
            visit(start, 0, 0, 0)
    assert negative > 0
    return closed, negative


def main():
    limit = 7
    exact = {a: traces(a, limit) for a in SETTINGS}
    laws = [{a: 1 for a in SETTINGS},
            {a: 1+int(a[0] == a[2])+7*int(a[0] ^ a[1] == a[2]) for a in SETTINGS},
            {a: 2+a[1] for a in SETTINGS if a[0] ^ a[1] == a[2]}]
    checks = greedy = terms = 0
    for t in range(1, limit+1):
        poly = signed_polynomial(t)
        assert all(len(mask) <= t for mask in poly)
        terms += len(poly)
        for law in laws:
            for size in range(BITS+1):
                for prefix in product(range(2), repeat=size):
                    part = {a: p for a, p in law.items() if a[:size] == prefix}
                    if part:
                        target = sum(p*exact[a][t-1] for a,p in part.items())/sum(part.values())
                        assert expected(poly, part) == target
                        checks += 1
            parent = expected(poly, law)
            support = law
            for b in range(BITS):
                children = [{a:p for a,p in support.items() if a[b] == bit} for bit in range(2)]
                value, support = max(((expected(poly, child), child) for child in children if child),
                                     key=lambda pair: pair[0])
                assert value >= parent
                parent = value
            assert len(support) == 1 and exact[next(iter(support))][t-1] == parent
            greedy += 1
    walks, cancellations = local_trace_control()
    print(f"{walks} signed/unsigned closed walks, {cancellations} pairs of negative factors")
    print(f"{checks} exact conditional traces, {terms} nonzero marginal terms, "
          f"{greedy} deterministic extractions through time {limit}")


if __name__ == "__main__":
    main()
