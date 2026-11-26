"""Independent rank characters, colour quotients and triangle propagation on bit formulas."""
from fractions import Fraction
from itertools import product
from laminar_dot_products import enumerate_factors, gate_formula, rank, recover


def characters(table):
    cells = list(table)
    rows = sorted({i for i,j in cells})
    cols = sorted({j for i,j in cells})
    coefficients = [0]*(min(len(rows),len(cols))+1)
    for flags in product((0,1), repeat=len(cells)):
        matrix = dict(zip(cells, flags))
        vectors = [sum(matrix.get((i,j),0) << t for t,j in enumerate(cols)) for i in rows]
        sign = sum(matrix[e]*table[e] for e in cells) % 2
        coefficients[rank(vectors)] += 1-2*sign
    return coefficients


def colour_quotient(table, pins, width=2):
    """Every vertex in this test is incident to a one. Return contracted graph and lists."""
    left = {i for i,j in table}
    right = {j for i,j in table}
    assert left.isdisjoint(right) and width == 2
    if {v for e,bit in table.items() if bit for v in e} != left | right:
        raise ValueError('not fully forced')
    parent = {v:v for v in left | right}

    def root(v):
        while v != parent[v]:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for (u,v), bit in table.items():
        if not bit:
            parent[root(v)] = root(u)
    allowed = {root(v):set(range(1,4)) for v in parent}
    for (v,h), bit in pins.items():
        coord = h if v in left else 1-h
        allowed[root(v)] &= {x for x in range(1,4) if x >> coord & 1 == bit}
    edges = {frozenset((root(u),root(v))) for (u,v),b in table.items() if b}
    return edges, allowed


def anchored_triangles(edges, lists):
    """Try all root edge colours; infer singletons until closure."""
    if any(len(edge) < 2 for edge in edges):
        return 0
    a,b = next(iter(edges))
    adj = {v:set() for v in lists}
    for edge in edges:
        u,v = edge
        adj[u].add(v)
        adj[v].add(u)
    total = 0
    for x in lists[a]:
        for y in lists[b] - {x}:
            domains = {v:s.copy() for v,s in lists.items()}
            domains[a], domains[b] = {x}, {y}
            queue = [v for v in domains if len(domains[v]) == 1]
            while queue:
                v = queue.pop()
                if len(domains[v]) != 1:
                    continue
                used = next(iter(domains[v]))
                for u in adj[v]:
                    if used in domains[u]:
                        domains[u].remove(used)
                        if len(domains[u]) == 1:
                            queue.append(u)
            if any(not s for s in domains.values()):
                continue
            if any(len(s) != 1 for s in domains.values()):
                return None
            total += 1
    return total


def triangle_grid(n, mode):
    edges = {(i*n+j, (i+1)*n+j) for i in range(n-1) for j in range(n)}
    edges |= {(i*n+j, i*n+j+1) for i in range(n) for j in range(n-1)}
    edges |= {(i*n+j, (i+1)*n+j+1) for i in range(n-1) for j in range(n-1)}
    table = {(i,i):0 for i in range(n*n)}
    for u,v in edges:
        table[u,v] = table[v,u] = 1
    pins = []
    if mode:
        pins = [('a',i,h,c >> h & 1) for i,c in [(0,1),(1,2)] for h in range(2)]
    if mode == 2:
        # Connect same-colour vertices in the triangulation.
        table[0,3] = table[3,0] = 1
    return table,pins


def check():
    mask = [(i,j) for i in range(2) for j in range(3)]
    tested = 0
    for entries in product((-1,0,1),repeat=6):
        table = {e:b for e,b in zip(mask,entries) if b >= 0}
        if not table:
            continue
        t = len({i for i,j in table})+len({j for i,j in table})
        coef = characters(table)
        for k in [1,2]:
            scaled = sum(Fraction(a,1 << (r*k)) for r,a in enumerate(coef))
            count = scaled*(Fraction(2) ** (k*t-len(table)))
            assert count == enumerate_factors(table,k)
        zero = {e:0 for e in table}
        coeff0 = characters(zero)
        k = 2*t+4
        norm0 = sum(Fraction(a,1 << (r*k)) for r,a in enumerate(coeff0))
        assert round((1 << k)*(norm0-1)) == coeff0[1]
        tested += 1
    print('masked rank characters, exact counts, and high-width rounding',tested)
    for n in [4,6,10]:
        counts = []
        for mode in [0,1,2]:
            raw,pins = triangle_grid(n,mode)
            table,k,decoded = recover(gate_formula(raw,2,pins))
            answer = anchored_triangles(*colour_quotient(table, decoded, k))
            assert answer == (6,1,0)[mode]
            counts.append(answer)
        print('raw triangulated grid zero/one/orbit test',n,counts)


if __name__ == '__main__':
    check()
