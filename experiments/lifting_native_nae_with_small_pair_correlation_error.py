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


if __name__ == '__main__':
    print(f"{latin_test()} exact five-sheet pair correlations; positive and negative rounding controls passed")
    print(f"{imperfect_test()} attained nonconstant-line errors on the two-sheet fixture")
    marked, removed, kept = geometry_test()
    print(f"{marked} cycle-marked sheets, {removed} native four-cycles removed across two layouts, "
          f"{kept} retained rows")
