"""Finite threshold obstructions for three binary radical directions."""

from itertools import combinations, product
from random import Random

from minimal_projective_obstructions import add_all, bipartite, obstruction, pencil_from_inverse
from quaternary_binary_line import pivot_via_pf, plus, wedge
from quaternary_descent import scaled_pair
from terminal_pfaffian_minors import mul, pfaffian


def threshold_order(graph, colours):
    n = len(graph)
    arcs = [[] for _ in range(2*n)]
    indeg = [0]*(2*n)
    for i,j in combinations(range(n),2):
        if colours[i] == colours[j]:
            continue
        for a,b in ((i,j),(j,i)):
            x,y = (a+n,b) if graph[i][j] else (a,b+n)
            arcs[x].append(y)
            indeg[y] += 1
    order = [i for i,d in enumerate(indeg) if d == 0]
    for x in order:
        for y in arcs[x]:
            indeg[y] -= 1
            if indeg[y] == 0:
                order.append(y)
    if len(order) != 2*n:
        return None
    ranks = [0]*(2*n)
    for idx,i in enumerate(order):
        ranks[i] = idx
    w = [ranks[i]-ranks[n+i] for i in range(n)]
    assert all((w[i]+w[j] > 0) == bool(graph[i][j]) and w[i]+w[j] != 0
               for i,j in combinations(range(n),2) if colours[i] != colours[j])
    return sorted(range(n),key=lambda v:abs(w[v]))


def check_small_signed_cycles():
    shapes = graphs = good = 0
    for sizes in combinations_with_repetitions(3):
        colours = [i for i,s in enumerate(sizes) for _ in range(s)]
        n = len(colours)
        edges = [(i,j) for i,j in combinations(range(n),2) if colours[i] != colours[j]]
        shapes += 1
        for k in range(1 << len(edges)):
            graph = [[0]*n for _ in colours]
            dual = [[0]*n for _ in colours]
            for bit,(i,j) in enumerate(edges):
                graph[i][j] = graph[j][i] = (k >> bit)&1
                dual[i][j] = dual[j][i] = 1 ^ graph[i][j]
            f,g = pfaffian(graph),pfaffian(dual)
            minimal = not any(f(s) and g(s) for s in range(1,1<<n))
            assert minimal == (threshold_order(graph,colours) is not None)
            graphs += 1
            good += minimal
    return shapes,graphs,good


def combinations_with_repetitions(n_colours):
    return (sizes for sizes in product(range(3),repeat=n_colours)
            if tuple(sorted(sizes)) == sizes)


def field_rank(rows):
    basis = {}
    for row in rows:
        row = list(row)
        while any(row):
            p = next(i for i,x in enumerate(row) if x)
            if p not in basis:
                inv = mul(row[p],row[p])
                basis[p] = [mul(x,inv) for x in row]
                break
            row = [x ^ mul(row[p],y) for x,y in zip(row,basis[p])]
    return len(basis)


def cut_rank(a, left):
    outside = sorted(set(range(len(a)))-set(left))
    return field_rank([[a[i][j] for j in outside] for i in left])


def check_phase_widths():
    rng = Random(784)
    cuts = 0
    for _ in range(100):
        n = rng.randint(4,22)
        k = rng.randrange(4)
        colours = [rng.randrange(3) for _ in range(n)]
        time = rng.sample(range(1,4*n+1),n)
        weight = [x*rng.choice((-1,1)) for x in time]
        graph = [[int(c != d and weight[i]+weight[j] > 0)
                  for j,d in enumerate(colours)] for i,c in enumerate(colours)]
        order = threshold_order(graph,colours)
        assert order is not None
        a,b = rng.sample(range(4),2)
        matrix = [[0]*(n+k) for _ in range(n+k)]
        for i,j in combinations(range(n+k),2):
            if j < n:
                val = (b if graph[i][j] else a) if colours[i] != colours[j] else 0
            else:
                val = rng.randrange(4)
            matrix[i][j] = matrix[j][i] = val
        extended = list(range(n,n+k)) + order
        for p in range(n+k+1):
            assert cut_rank(matrix,extended[:p]) <= k+2
            cuts += 1
    return cuts


def check_inflated_witnesses():
    seed = [[0,1,1,0],[2,0,2,0],[3,3,0,3],[0,0,1,0]]
    square_minors = 0
    for new_value in (0,1):
        seed[0][0] = new_value
        for size in range(1,5):
            for rows in combinations(range(4),size):
                for cols in combinations(range(4),size):
                    minor = tuple(seed[i][j] for i in rows for j in cols)
                    assert not obstruction(minor)
                    square_minors += 1
    seed[0][0] = 0
    subcases = 0
    for m in range(1,5):
        n = m+3
        h = [[int(i<j) if i<m and j<m else seed[max(0,i-m+1)][max(0,j-m+1)]
              for j in range(n)] for i in range(n)]
        den,num = pencil_from_inverse(h,2)
        assert scaled_pair([den]) is None
        pf0,pf1 = pfaffian(den),pfaffian(num)
        full = (1 << (2*n))-1
        assert [s for s in range(full+1) if pf1(s) and not pf0(s)] == [full]
        subcases += full+1
        # A strict triangular Ferrers profile has weights comparing i and j.
        core = list(range(m))+list(range(n,n+m))
        colours = [0]*m+[1]*m
        b = bipartite(h)
        graph = [[b[i][j] for j in core] for i in core]
        order = threshold_order(graph,colours)
        assert order is not None
        whole_order = sorted(set(range(2*n))-set(core))+[core[i] for i in order]
        for p in range(2*n+1):
            assert cut_rank(b,whole_order[:p]) == cut_rank(num,whole_order[:p]) <= 8
            assert cut_rank(den,whole_order[:p]) <= 10
    return square_minors,subcases


def check_four_lines():
    r,s = [1,0,1,1],[0,1,1,2]
    q = wedge(r,s)
    b,g = ([[0]*4 for _ in range(4)] for _ in range(2))
    for i,j in [(0,1),(2,3),(0,2)]:
        b[i][j] = b[j][i] = q[i][j]
        g[i][j] = g[j][i] = 1
    assert threshold_order(g,[0,1,2,3]) is None
    assert (pfaffian(b)(15),pfaffian(plus(b,q))(15)) == (3,2)
    c1 = pivot_via_pf(b,15)
    u,v = ([add_all(mul(x,y) for x,y in zip(row,col)) for row in c1] for col in (r,s))
    c0 = plus(c1,wedge(u,[mul(3,x) for x in v]))
    assert scaled_pair([c0]) is None
    assert [d for d in range(16) if pfaffian(c1)(d) and not pfaffian(c0)(d)] == [15]


if __name__ == '__main__':
    print('colour sizes, colourings, threshold outcomes:', check_small_signed_cycles())
    print('quaternary threshold-order cuts with exceptions:', check_phase_widths())
    print('seed minors, direct inflated witness subsets:', check_inflated_witnesses())
    check_four_lines()
    print('four-line threshold obstruction: all 16 subsets')
