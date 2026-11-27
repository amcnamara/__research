"""Ordinary and coherent metric splits, with a marked-cut decoder."""

from itertools import combinations, product

from three_hole_augmentations import two_sat


def graph_metric(n, edges):
    d = [[0 if i == j else n+1 for j in range(n)] for i in range(n)]
    for i, j in edges:
        d[i][j] = d[j][i] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k]+d[k][j])
    return d if max(d[0]) <= n else None


def tight(d):
    n = len(d)
    return [(i,j,k) for i in range(n) for j,k in combinations(range(n),2)
            if i != j and i != k and d[j][i]+d[i][k] == d[j][k]]


def valid(cols, constraints):
    return all(cols[i] in (cols[j], cols[k]) for i,j,k in constraints)


def subtractable(d, cols):
    # Integral distances and split slacks in {0,2} allow epsilon = 1/2.
    n = len(d)
    diff = [[2*d[i][j] - int(cols[i] != cols[j]) for j in range(n)] for i in range(n)]
    return (min(map(min,diff)) >= 0 and
            all(diff[i][j] <= diff[i][k]+diff[k][j] for i,j,k in product(range(n), repeat=3)))


def twice_isolation(d, cols):
    left = [i for i,v in enumerate(cols) if v == 0]
    right = [i for i,v in enumerate(cols) if v == 1]
    return min(max(0, max(d[a][c]+d[b][e], d[a][e]+d[b][c])-d[a][b]-d[c][e])
               for a,b in product(left, repeat=2) for c,e in product(right, repeat=2))


def prepare_pair(d, rows, u, v):
    pins = {}
    for z in range(len(d)):
        if d[z][u]+d[u][v] == d[z][v]:
            pins[z] = 0
        elif d[z][v]+d[u][v] == d[z][u]:
            pins[z] = 1
    cover = set()
    for row in rows:
        if all(i not in pins and i not in cover for i in row):
            cover.update(row)
    return pins, sorted(cover)


def complete_pair(n, rows, s, t, pins, cover):
    for values in product((0,1), repeat=len(cover)):
        fixed = pins | dict(zip(cover, values))
        clauses = [((s+1, t+1)), (-(s+1), -(t+1))]
        for i,value in fixed.items():
            lit = i+1 if value else -(i+1)
            clauses.append((lit,lit))
        impossible = False
        for i,j,k in rows:
            for forbidden in ((0,1,1),(1,0,0)):
                row = tuple(zip((i,j,k),forbidden))
                if any(a in fixed and fixed[a] != b for a,b in row):
                    continue
                lits = [a+1 if b == 0 else -(a+1) for a,b in row if a not in fixed]
                if not lits:
                    impossible = True
                    break
                assert len(lits) <= 2
                clauses.append((lits[0],lits[-1]))
            if impossible:
                break
        if impossible:
            continue
        solution = two_sat(n, clauses)
        if solution is not None:
            word = tuple(int(i+1 in solution) for i in range(n))
            assert valid(word, rows) and word[s] != word[t]
            return word
    return None


def metric_controls(d, check_alpha=False):
    n = len(d)
    rows = tight(d)
    cuts = []
    coherent = []
    for after in product((0,1), repeat=n-1):
        cols = (0,)+after
        assert valid(cols, rows) == subtractable(d, cols)
        if any(cols) and valid(cols, rows):
            cuts.append(cols)
        if any(cols) and check_alpha and twice_isolation(d, cols) > 0:
            coherent.append(cols)
    prepared = {(a,b):prepare_pair(d,rows,a,b) for a,b in combinations(range(n),2)}
    # A spanning tree is sufficient for completeness. Choose one of minimum
    # bottleneck cover cost by adding reachable pairs in cost order.
    reached = {0}
    tree = []
    while len(reached) < n:
        edge = min((pair for pair in prepared if len(reached.intersection(pair))==1),
                   key=lambda pair:len(prepared[pair][1]))
        tree.append(edge)
        reached.update(edge)
    queries = 0
    for s,t in combinations(range(n),2):
        found = any(complete_pair(n,rows,s,t,*prepared[edge]) is not None for edge in tree)
        assert found == any(c[s] != c[t] for c in cuts)
        queries += 1
    return cuts, coherent, queries, max(len(prepared[e][1]) for e in tree)


def signed_row_controls():
    hits = 0
    for seed in product((0,1), repeat=3):
        if len(set(seed)) == 1:
            continue
        minor = next(j for j in range(3) if seed.count(seed[j]) == 1)
        j,k = [i for i in range(3) if i != minor]
        for flip in product((0,1), repeat=3):
            vals = [old^change for old,change in zip(seed,flip)]
            assert (len(set(vals))>1) == (flip[minor] in (flip[j], flip[k]))
            hits += 1
    return hits


if __name__ == '__main__':
    checks = graphs = 0
    pairs = list(combinations(range(4),2))
    for mask in range(1<<len(pairs)):
        d = graph_metric(4, [e for j,e in enumerate(pairs) if mask>>j&1])
        if d is not None:
            _,_,count,_ = metric_controls(d)
            checks += count
            graphs += 1
    cube = [[(i^j).bit_count() for j in range(8)] for i in range(8)]
    cuts, coherent, _, width = metric_controls(cube,True)
    assert len(cuts) == 3 and not coherent and width == 0
    k23 = graph_metric(5, list(product(range(2),range(2,5))))
    empty, _, _, k_width = metric_controls(k23,True)
    assert not empty and k_width == 0
    print('Signed-row comparisons, connected four-site graphs and marked queries:',
          signed_row_controls(), graphs, checks)
    print('Cube ordinary splits, coherent splits and cover size:', len(cuts),len(coherent),width)
    print('K2,3 ordinary splits and cover size:', len(empty), k_width)
