"""Compare affine CSS conversion to graph orbits and check binary-code duality."""
from itertools import combinations, permutations, product
from random import Random


def linear_solve(equations):
    pivots = {}
    for row, rhs in equations:
        while row:
            p = row.bit_length()-1
            if p not in pivots:
                pivots[p] = row, rhs
                break
            other, bit = pivots[p]
            row ^= other
            rhs ^= bit
        if not row and rhs:
            return None
    x = 0
    for p, (row, bit) in sorted(pivots.items()):
        if (row & x).bit_count() % 2 != bit:
            x |= 1 << p
    return x


def components(rows):
    unseen = set(range(len(rows)))
    result = []
    while unseen:
        comp = {unseen.pop()}
        stack = list(comp)
        while stack:
            i = stack.pop()
            new = {j for j in unseen if rows[i] >> j & 1}
            stack.extend(new)
            comp |= new
            unseen -= new
        result.append(sorted(comp))
    return result


def recover(rows):
    maps = [None]*len(rows)
    for comp in components(rows):
        n = len(comp)
        A = [sum(((rows[i] >> j) & 1) << t for t, j in enumerate(comp)) for i in comp]
        eqs = []
        for i, j in combinations(range(n), 2):
            edge = A[i] >> j & 1
            row = ((A[i] & A[j]) << n) | (((1 << i) | (1 << j)) if edge else 0)
            eqs.append((row, edge))
        for anchor in (1 << n, A[0] << n):
            s = linear_solve(eqs + [(anchor, 0)])
            if s is not None:
                break
        else:
            return None
        for i, v in enumerate(comp):
            a, b = s >> i & 1, s >> (n+i) & 1
            c = (A[i] & (s >> n)).bit_count() % 2
            def project(h):
                x, z = h & 1, h >> 1
                return (a*x ^ b*z) | ((c*x ^ (1 ^ a)*z) << 1)
            qmap = [0]*4
            for h in (1, 2, 3):
                qmap[h] = int(bool(project(h))) | (int(bool(h ^ project(h))) << 1)
            assert sorted(qmap) == list(range(4))
            maps[v] = qmap
    return maps


def transform(x, z, maps, affine=False):
    tx = tz = 0
    for i, table in enumerate(maps):
        h = table[((x >> i) & 1) | (((z >> i) & 1) << 1)]
        if affine:
            h ^= 3 ^ table[3]
        tx |= (h & 1) << i
        tz |= (h >> 1) << i
    return tx, tz


def local_complement(rows, v):
    neighbors = rows[v]
    return tuple(r ^ ((neighbors ^ (1 << i)) if neighbors >> i & 1 else 0)
                 for i, r in enumerate(rows))


def is_bipartite(rows):
    return any(all(not (r & (spin if spin >> i & 1 else ~spin)) for i, r in enumerate(rows))
               for spin in range(1 << len(rows)))


def orbit_answer(rows, known):
    if rows not in known:
        orbit = {rows}
        pending = [rows]
        while pending:
            g = pending.pop()
            for v in range(len(g)):
                h = local_complement(g, v)
                if h not in orbit:
                    pending.append(h)
                    orbit.add(h)
        answer = any(is_bipartite(g) for g in orbit)
        known.update(dict.fromkeys(orbit, answer))
    return known[rows]


def check_graphs():
    graphs = accepted = transported = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        orbit = {}
        for graph in range(1 << len(pairs)):
            A = [0]*n
            for j, (a, b) in enumerate(pairs):
                if graph >> j & 1:
                    A[a] |= 1 << b
                    A[b] |= 1 << a
            maps = recover(A)
            assert bool(maps) == orbit_answer(tuple(A), orbit)
            graphs += 1
            if not maps:
                continue
            accepted += 1
            L = [(x, sum(((x & r).bit_count() % 2) << i for i, r in enumerate(A)))
                 for x in range(1 << n)]
            raw = {transform(x, z, maps) for x, z in L}
            cols, dual = {x for x, _ in raw}, {z for _, z in raw}
            assert raw == set(product(cols, dual))
            assert all((x & z).bit_count() % 2 == 0 for x, z in raw)
            aff = {transform(x, z, maps, True) for x, z in L}
            assert aff == raw
            for x, z in L:
                y, w = transform(x, z, maps, True)
                assert x & z == y & w
                transported += 1
    return graphs, accepted, transported


def possible_swaps(C, D, n):
    cuts = [mask for mask in range(1 << n) if all((mask & c) in C for c in C)]
    return {frozenset((mask & c) | (~mask & d) for c in C for d in D) for mask in cuts}


def check_css():
    rng = Random(28737)
    gl = [(0,)+p for p in permutations((1, 2, 3))]
    maps_checked = css_outputs = 0
    for n in range(1, 6):
        for _ in range(10):
            C = {0}
            for _ in range(rng.randrange(n+1)):
                g = rng.randrange(1 << n)
                C |= {c ^ g for c in C}
            D = {z for z in range(1 << n) if all(not ((z & c).bit_count() % 2) for c in C)}
            allowed = possible_swaps(C, D, n)
            candidates = (product(gl, repeat=n) if n <= 3 else
                          (tuple(rng.choice(gl) for _ in range(n)) for _ in range(90)))
            for t in candidates:
                maps_checked += 1
                image = {transform(c, d, t) for c in C for d in D}
                X = {x for x, _ in image}
                Z = {z for _, z in image}
                if len(X)*len(Z) == len(image):
                    css_outputs += 1
                    assert frozenset(X) in allowed
    return maps_checked, css_outputs


if __name__ == '__main__':
    print('Graphs, accepted CSS orbits (counting labelled graphs), transported words:', check_graphs())
    print('Local coordinate maps, CSS outputs checked for duality:', check_css())
