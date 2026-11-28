"""Exact finite controls for NAE clone mixing, word rounding, and sheet deletion."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random


ROWS = [(1, -2, 3), (-1, 2, 4), (5, 6, -7)]
COLORS = [0, 1, 0]


def row_loss(row, x):
    return len({x[abs(v)] * (1 if v > 0 else -1) for v in row}) == 1


def independent_loss(rows, means):
    total = Fraction()
    for row in rows:
        signed = [means[abs(v)] * (1 if v > 0 else -1) for v in row]
        total += 1 + sum(a*b for a,b in combinations(signed, 2))
    return total / (4*len(rows))


def rounded_loss(rows, means):
    partial = dict(means)
    bound = independent_loss(rows, partial)
    for v in sorted(partial):
        old = partial[v]
        children = {}
        for sign in (-1, 1):
            if old == -sign:
                continue
            partial[v] = sign
            children[sign] = independent_loss(rows, partial)
        partial[v] = min(children, key=children.get)
        assert children[partial[v]] <= bound
        bound = children[partial[v]]
    assert bound == Fraction(sum(row_loss(row, partial) for row in rows), len(rows))
    return bound


def candidate_loss(rows, colors, perms, clones, deleted):
    failed = total = 0
    for row, color in zip(rows, colors):
        for triple in perms[color]:
            for a in range(len(triple[0])):
                if a in deleted:
                    continue
                signs = [(1 if v>0 else -1)*clones[abs(v)][p[a]] for v,p in zip(row, triple)]
                failed += signs[0] == signs[1] == signs[2]
                total += 1
    return Fraction(failed, total)


def latin_test():
    rng = Random(5101)
    q = 5
    perms = [[[[ (a + j*t + (j+1)*color) % q for a in range(q)] for j in range(3)]
              for t in range(q)] for color in range(2)]
    patterns = list(product((-1,1), repeat=q))
    checks = 0
    for color in range(2):
        for j,k in combinations(range(3), 2):
            pairs = [(tri[j][a], tri[k][a]) for tri in perms[color] for a in range(q)]
            assert Counter(pairs) == Counter(product(range(q), repeat=2))
            for x in patterns:
                for y in patterns:
                    assert sum(x[u]*y[v] for u,v in pairs) == sum(x)*sum(y)
                    checks += 1
    masks = [set(), {0}, {1,3}]
    for _ in range(80):
        clones = {v: rng.choice(patterns) for v in range(1,8)}
        means = {v: Fraction(sum(x),q) for v,x in clones.items()}
        expected = independent_loss(ROWS, means)
        assert candidate_loss(ROWS, COLORS, perms, clones, set()) == expected
        recovered = rounded_loss(ROWS, means)
        for mask in masks:
            retained = candidate_loss(ROWS, COLORS, perms, clones, mask)
            beta = Fraction(len(mask),q)
            assert recovered <= expected <= (1-beta)*retained+beta
    for vals in product((-1,1), repeat=7):
        x = dict(enumerate(vals,1))
        clones = {i:[s]*q for i,s in x.items()}
        for mask in masks:
            assert candidate_loss(ROWS, COLORS, perms, clones, mask) == independent_loss(ROWS,x)
    return checks


def imperfect_test():
    # A permutation on two sheets acts by +1 or -1 on the nonconstant line.
    choices = [(0,0,0), (0,0,1), (0,1,0)]
    perms = [[[[a^s for a in range(2)] for s in c] for c in choices]]
    perms.append(perms[0])  # A second formal color with the same finite test permutations.
    rows = [(1,-2,3), (3,4,1)]
    lam = max(abs(Fraction(sum((-1)**(c[j]^c[k]) for c in choices), len(choices)))
              for j,k in combinations(range(3), 2))
    assert lam == Fraction(1,3)
    attained = 0
    for bits in product((-1,1), repeat=8):
        clones = {v:bits[2*v-2:2*v] for v in range(1, 5)}
        means = {v:Fraction(sum(y),2) for v,y in clones.items()}
        expected = independent_loss(rows, means)
        full = candidate_loss(rows, [0,1], perms, clones, set())
        assert abs(full-expected) <= 3*lam/4
        kept = candidate_loss(rows, [0,1], perms, clones, {0})
        assert rounded_loss(rows, means) <= expected <= (kept+1)/2 + 3*lam/4
        for j,k in combinations(range(3),2):
            x, y = clones[j+1], clones[k+1]
            corr = Fraction(sum(x[tr[j][a]]*y[tr[k][a]] for tr in perms[0] for a in range(2)), 6)
            err = abs(corr-Fraction(sum(x)*sum(y),4))
            assert err <= lam
            attained += err == lam
    assert attained
    return attained


def geometric_perms():
    # The parabola in F_13^2 is Sidon: the clean bipartite part has no 4-cycle.
    # Pair its twelve disjoint perfect matchings to get six general permutations.
    p = 13
    n = 2*p*p
    def at(side, x, y):
        return side*p*p+(x%p)*p+(y%p)
    perms = []
    for g in range(6):
        perm = []
        for side,x,y in product(range(2), range(p), range(p)):
            s = 2*g + side
            direction = 1 if side == 0 else -1
            perm.append(at(1-side, x+direction*s, y+direction*s*s))
        # Two interchanged sheets create parallel edges. One fixed sheet creates loops.
        perm += [n+1,n,n+2]
        assert len(set(perm)) == len(perm)
        perms.append(perm)
    return perms,n


def cyclic_balls(perms, radius):
    n = len(perms[0])
    adj = [[] for _ in range(n)]
    for g,p in enumerate(perms):
        for a,b in enumerate(p):
            edge_id = g*n+a
            adj[a].append((b,edge_id))
            adj[b].append((a,edge_id))
    marked = set()
    for a in range(n):
        ball, frontier = {a},{a}
        for _ in range(radius):
            frontier = {b for v in frontier for b,_ in adj[v]} - ball
            ball.update(frontier)
        edges = {edge for v in ball for b,edge in adj[v] if b in ball}
        if len(edges) >= len(ball):
            marked.add(a)
    return marked


def build_graph(rows, colors, generators, perms, deleted):
    graph = defaultdict(list)
    for i,(row,color) in enumerate(zip(rows, colors)):
        for t, triple in enumerate(generators[color]):
            for a in range(len(perms[0])):
                if a in deleted:
                    continue
                center = ('c', i, t, a)
                for v,g in zip(row,triple):
                    site = ('v', abs(v), perms[g][a])
                    graph[center].append((site,g+1))
                    graph[site].append((center,-g-1))
    for adj in graph.values():
        assert len({dart for _,dart in adj}) == len(adj)
    return graph


def short_native_cycles(graph, perms, cutoff):
    cycles = {}
    for base in graph:
        if base[0] != 'c':
            continue
        def visit(path, darts):
            here = path[-1]
            for there,dart in graph[here]:
                if there == base and len(path) >= 4:
                    steps = darts + [dart]
                    assert all(a != -b for a,b in zip(steps, steps[1:]+steps[:1]))
                    for a,b,g in zip(path,path[1:]+[base],steps):
                        if g>0:
                            assert perms[g-1][a[-1]] == b[-1]
                        else:
                            assert perms[-g-1][b[-1]] == a[-1]
                    edge_set = frozenset(frozenset((a,b)) for a,b in zip(path,path[1:]+[base]))
                    cycles[edge_set] = frozenset(v[-1] for v in path if v[0]=='c')
                elif len(path) < cutoff and there not in path:
                    visit(path+[there], darts+[dart])
        visit([base], [])
    return cycles


def geometry_test():
    perms, clean_size = geometric_perms()
    marked = cyclic_balls(perms,2)
    assert marked == set(range(clean_size,clean_size+3))
    geometries = [(ROWS, COLORS, [[(0,1,2)],[(3,4,5)]]),
                  ([ROWS[0]], [0], [[(0,1,2),(3,4,5)]])]
    removed = 0
    kept = 0
    for rows,colors,gens in geometries:
        before = build_graph(rows,colors,gens,perms,set())
        after = build_graph(rows,colors,gens,perms,marked)
        bad = short_native_cycles(before,perms,4)
        assert bad and all(centers <= marked for centers in bad.values())
        # A length-4 closed walk fits inside every radius-two ball along it.
        assert not short_native_cycles(after,perms,4)
        removed += len(bad)
        count = sum(v[0]=='c' for v in after)
        assert count == clean_size * sum(len(gens[c]) for c in colors) and count > 0
        kept += count
    return len(marked), removed, kept


def short_loop_or_parallel(perms):
    multiplicity = Counter(tuple(sorted((a,b))) for perm in perms for a,b in enumerate(perm))
    return {v for (a,b),count in multiplicity.items() if a == b or count >= 2 for v in (a,b)}


def assert_bicycle_free(perms, radius):
    n = len(perms[0])
    adj = [[] for _ in range(n)]
    for g,perm in enumerate(perms):
        for a,b in enumerate(perm):
            adj[a].append((b,n*g+a))
            adj[b].append((a,n*g+a))
    for start in range(n):
        ball, frontier = {start},{start}
        for _ in range(radius):
            frontier = {v for u in frontier for v,_ in adj[u]} - ball
            ball.update(frontier)
        edges = {e for u in ball for v,e in adj[u] if v in ball}
        assert len(edges) <= len(ball)


def exact_pruning_test():
    perms,n = geometric_perms()
    core = [perm[:n] for perm in perms]
    # Make two new parallel edges between previously disjoint clean graphs.
    # Their distinct formal generators enter the same site clone.
    doubled = [p + [v+n for v in p] for p in core]
    a,b = 0,n+n//2
    for g in (0,3):
        other = doubled[g].index(b)
        doubled[g][a],doubled[g][other] = doubled[g][other],doubled[g][a]
    assert_bicycle_free(doubled,2)
    marks = short_loop_or_parallel(doubled)
    assert marks == {a,b}
    before = build_graph([ROWS[0]], [0], [[(0,1,2),(3,4,5)]], doubled, set())
    after = build_graph([ROWS[0]], [0], [[(0,1,2),(3,4,5)]], doubled, marks)
    losses = [len(adj)-len(after.get(v,())) for v,adj in before.items() if v[0]=='v']
    assert max(losses) == 2

    # Shorten one two-edge permutation path to a loop and a bypass.
    loop = [p.copy() for p in core]
    tail = loop[0].index(0)
    loop[0][tail],loop[0][0] = loop[0][0],loop[0][tail]
    assert_bicycle_free(loop,1)
    assert short_loop_or_parallel(loop) == {0}
    assert all(sum(p.index(v) == 0 for p in loop) <= 2 for v in range(n))
    return len(marks), max(losses)


def interaction(rows, n):
    matrix = [[0]*n for _ in range(n)]
    for row in rows:
        for a,b in combinations(row,2):
            u,v = abs(a)-1,abs(b)-1
            coefficient = 1 if a*b>0 else -1
            matrix[u][v] += coefficient
            matrix[v][u] += coefficient
    return matrix


def times(matrix, x):
    return [sum(w*y for w,y in zip(row,x)) for row in matrix]


def dual_matrix(matrix, h):
    out = [row.copy() for row in matrix]
    for i,z in enumerate(times(matrix,h)):
        out[i][i] -= h[i]*z
    assert times(out,h) == [0]*len(h)
    return out


def positive_definite(matrix):
    # Exact Schur complements. Strict positivity is used on the regularized matrix.
    m = [list(map(Fraction,row)) for row in matrix]
    for i in range(len(m)):
        pivot = m[i][i]
        if pivot <= 0:
            return False
        for j in range(i+1,len(m)):
            scale = m[j][i]/pivot
            for k in range(j,len(m)):
                m[k][j] = m[j][k] = m[j][k] - scale*m[i][k]
    return True


def lifted_rows(rows, perms):
    k = len(perms[0][0])
    return [tuple((1 if v>0 else -1)*(1+(abs(v)-1)*k+perm[a])
                  for v,perm in zip(row,triple))
            for row in rows for triple in perms for a in range(k)]


def constant_sheet_test(base, lifted, k, repeats):
    for i,row in enumerate(lifted):
        assert [sum(row[j*k:(j+1)*k]) for j in range(len(base))] == [
            repeats*w for w in base[i//k]]


def corrupted_margin_test():
    base_h = [1]*4+[-1]*4
    base_rows = [r for r in combinations(range(1,9),3) if r[0] <= 4 < r[-1]]
    assert len(base_rows)==48 and set(Counter(v for r in base_rows for v in r).values())=={18}
    original = interaction(base_rows,8)
    base_dual = dual_matrix(original,base_h)
    for i in range(8):
        for j in range(8):
            w = 0 if i==j else 4 if base_h[i]==base_h[j] else 6
            assert original[i][j] == w and base_dual[i][j] == w + 12*(i==j)
    # The old orthogonal eigenvalues are 48 on the constants and 8 on each
    # zero-sum shore. All seven directions are verified simultaneously.
    vectors = [[1]*8]
    for start in (0,4):
        for j in range(1,4):
            v = [0]*8
            v[start],v[start+j] = 1,-1
            vectors.append(v)
    for i,v in enumerate(vectors):
        assert times(base_dual,v) == [(48 if i==0 else 8)*a for a in v]

    # A separate two-sheet cover has lambda=1/3 and nonzero transverse action.
    patterns = ((0,0,0),(0,0,1),(0,1,0))
    imperfect = [[[a^s for a in range(2)] for s in c] for c in patterns]
    imp_matrix = interaction(lifted_rows(base_rows,imperfect),16)
    constant_sheet_test(original,imp_matrix,2,len(imperfect))
    transverse = [[imp_matrix[2*i][2*j]-imp_matrix[2*i][2*j+1] for j in range(8)]
                  for i in range(8)]
    for i in range(8):
        assert [imp_matrix[2*i+1][2*j]-imp_matrix[2*i+1][2*j+1] for j in range(8)] == [
            -w for w in transverse[i]]
    assert 0 < max(sum(map(abs,row)) for row in transverse) <= 2*Fraction(1,3)*18*3

    k = 3
    latin = [[[(a+j*t)%k for a in range(k)] for j in range(3)] for t in range(k)]
    h = [v for v in base_h for _ in range(k)]
    n = len(h)
    full = lifted_rows(base_rows,latin)
    matrix = interaction(full,n)
    constant_sheet_test(original,matrix,k,len(latin))
    # Every old interaction block is the constant matrix; transverse action is zero.
    assert all(matrix[i][j] == original[i//k][j//k] for i in range(n) for j in range(n))
    dual = dual_matrix(matrix,h)
    assert all(dual[i][i] == 12*k for i in range(n))
    base_margin = 8*k
    assert base_margin == Fraction(4,9)*18*k

    rng = Random(9911)
    shuffled = full.copy()
    rng.shuffle(shuffled)
    deleted,rem = [],[]
    load = Counter()
    for row in shuffled:
        if all(load[v] < 2 for v in row):
            deleted.append(row)
            load.update(row)
        else:
            rem.append(row)
    assert max(load.values()) == 2
    corrupted = []
    changed_sites = set()
    changed = 0
    for row in rem:
        if changed_sites.isdisjoint(row):
            # Turn the planted minority into a majority, deliberately incurring loss at h.
            vals = [h[v-1] for v in row]
            minority = 1 if vals.count(1)==1 else -1
            altered = tuple(-v if h[v-1]==minority else v for v in row)
            corrupted.append(altered)
            changed_sites.update(row)
            changed += 1
        else:
            corrupted.append(row)
    assert changed >= 2
    defect = dual_matrix(interaction(corrupted,n),h)
    perturb = max(sum(abs(a-b) for a,b in zip(old,new)) for old,new in zip(dual,defect))
    assert perturb <= 4*2 + 8
    certified = base_margin - 4*2 - 8
    # Strict independent verification at a slightly smaller positive margin.
    gamma = certified-1
    assert gamma > 0 and positive_definite([
        [defect[i][j] - gamma*(i==j) + Fraction((gamma+1)*h[i]*h[j],n) for j in range(n)]
        for i in range(n)])
    witness = dict(enumerate(h,1))
    losses_h = sum(row_loss(row,witness) for row in corrupted)
    assert losses_h == changed
    unsigned = interaction([tuple(map(abs,row)) for row in corrupted],n)
    samples = [tuple(c) for sz in (0,1,2) for c in combinations(range(n),sz)]
    samples.extend(tuple(rng.sample(range(n),rng.randrange(n+1))) for _ in range(80))
    for chosen in samples:
        cut = set(chosen)
        x = [(-h[i] if i in cut else h[i]) for i in range(n)]
        word = dict(enumerate(x,1))
        losses = sum(row_loss(row,word) for row in corrupted)
        energy = sum(a*b for a,b in zip(x,times(defect,x)))
        d = min(len(cut),n-len(cut))
        assert energy == 8*(losses-losses_h)
        assert energy >= 4*certified*Fraction(d*(n-d),n)
        crossing = sum(unsigned[i][j] for i in cut for j in range(n) if j not in cut)
        split_rows = sum(0 < sum(abs(v)-1 in cut for v in row) < 3 for row in corrupted)
        assert crossing == 2*split_rows
        assert crossing >= certified*Fraction(d*(n-d),n)
    return len(deleted), changed, certified, len(samples)


if __name__ == '__main__':
    print(f"{latin_test()} exact five-sheet pair correlations; positive and negative rounding controls passed")
    print(f"{imperfect_test()} attained nonconstant-line errors on the two-sheet fixture")
    marked, removed, kept = geometry_test()
    print(f"{marked} cycle-marked sheets, {removed} native four-cycles removed across two layouts, "
          f"{kept} retained rows")
    marked, lost = exact_pruning_test()
    print(f"cycle-only pruning: {marked} parallel-cycle sheets, maximum incidence loss {lost}; loop checked")
    deleted, changed, margin, words = corrupted_margin_test()
    print(f"24-site Latin lift: {deleted} rows deleted, {changed} sign corruptions, margin >= {margin}, "
          f"{words} exact loss/Hamming and unsigned-cut controls")
