"""Checks for seeded NAE flips, directed terminal routes and private Kempe swaps."""

from collections import defaultdict, deque
from itertools import combinations, permutations, product
from random import Random


def accepts(rows, w):
    return all(w[h] in (w[a], w[b]) for h, a, b in rows)


def reaches_two(graph, roots, terminals):
    used = {v: i for i, group in enumerate(terminals) for v in group}
    adj = defaultdict(set)
    def edge(u, v):
        adj[u].add(v)
    for v, out in enumerate(graph):
        edge((v, 0), (v, 1))
        if v in used:
            edge((v, 1), ('block', used[v]))
        else:
            for w in out:
                edge((v, 1), (w, 0))
    for root in roots:
        edge('S', (root, 0))
    for i in range(2):
        edge(('block', i), 'T')
    for _ in range(2):
        pred = {'S': None}
        queue = deque(['S'])
        while queue and 'T' not in pred:
            u = queue.popleft()
            for v in adj[u]:
                if v not in pred:
                    pred[v] = u
                    queue.append(v)
        if 'T' not in pred:
            return False
        v = 'T'
        while pred[v] is not None:
            u = pred[v]
            adj[u].remove(v)
            adj[v].add(u)
            v = u
    return True


def terminal_options(graph):
    # Tiny exhaustive ground truth for the cycle list in this control.
    options = {(v,) for v, out in enumerate(graph) if not out}
    for size in range(2, len(graph) + 1):
        for p in permutations(range(len(graph)), size):
            if p[0] == min(p) and all(p[(j+1) % size] in graph[u] for j, u in enumerate(p)):
                options.add(tuple(sorted(p)))
    return options


def check_graphs():
    tested = 0
    for n in (3, 4):
        choices = [((), *combinations([j for j in range(n) if i != j], 2))
                   for i in range(n)]
        for graph in product(*choices):
            rows = [(i, *a) for i, a in enumerate(graph) if a]
            words = [w for w in product(range(2), repeat=n) if accepts(rows, w)]
            targets = [(s, t) for s, t in combinations(terminal_options(graph), 2)
                       if set(s).isdisjoint(t)]
            for b, f in combinations(range(n), 2):
                flow = any(reaches_two(graph, (b, f), pair) for pair in targets)
                assert flow == any(w[b] != w[f] for w in words)
                tested += 1
    return tested


def dense_cycles():
    tested = 0
    for n in (6, 8, 10):
        rows = [(i, (i+1) % n, (i+2) % n) for i in range(n)]
        words = [w for w in product(range(2), repeat=n) if accepts(rows, w)]
        assert len(words) == 4
        for b, f in combinations(range(n), 2):
            assert any(w[b] != w[f] for w in words) == ((b-f) % 2 == 1)
            tested += 1
    return tested


def trace_closure(rows, n, b, zeros):
    out = defaultdict(list)
    for h, u, v in rows:
        out[h].append((u, v))
    assert all(h in zeros or len(r) <= 1 for h, r in out.items())

    def try_trace(trail, head):
        if head in zeros:
            return None
        if head not in trail and out[head]:
            for successor in out[head][0]:
                found = try_trace(trail | {head}, successor)
                if found is not None:
                    return found
            return None
        ones = trail | {head}
        changed = True
        while changed:
            old = len(ones)
            for h, u, v in rows:
                if u in ones and v in ones:
                    ones.add(h)
            changed = old != len(ones)
        if ones & zeros:
            return None
        return tuple(int(i in ones) for i in range(n))

    return try_trace(set(), b)


def trace_controls():
    rng = Random(737514)
    checked = positive = 0
    for n in range(4, 9):
        for _ in range(100):
            zeros = {0} if n == 4 else {0, 1}
            b = n-1
            rows = []
            for h in range(n):
                tails = [i for i in range(n) if i != h]
                for _ in range(rng.randrange(1,5) if h in zeros else rng.randrange(2)):
                    u, v = rng.sample(tails, 2)
                    rows.append((h, u, v))
            result = trace_closure(rows, n, b, zeros)
            actual = any(w[b] and all(not w[i] for i in zeros) and accepts(rows, w)
                         for w in product(range(2), repeat=n))
            assert (result is not None) == actual
            if result is not None:
                assert accepts(rows,result) and result[b] and not any(result[i] for i in zeros)
                positive += 1
            checked += 1
    return checked, positive


def guarded_seed():
    checked = 0
    for a, b, c in product(range(2), repeat=3):
        penalties = []
        for s, j, k in product(range(2), repeat=3):
            rows = [(1,a,j), (1-j,s,0), (1-s,b,k), (1-k,c,0)]
            if all(len(set(row)) == 2 for row in rows):
                penalties.append(sum(x == y == 1 for x,y,_ in (rows[1], rows[3])))
                checked += 1
        assert min(penalties) == (a == b == c == 1)
    return checked


def one_exception(formula):
    f = ('F', 0)
    rows = []
    source = []
    for i, clause in enumerate(formula):
        h, nxt, z, d = ('head', i), ('head', i+1), ('zero', i), ('aux', i)
        q = tuple(('option', 3*i+j) for j in range(3))
        rows += [(h,q[0],d), (d,q[1],q[2]), (f,h,z)]
        rows += [(x,nxt,z) for x in q]
        source += list(zip(q, clause))
    rows += [(f,x,y) for (x,a),(y,b) in combinations(source,2) if a == -b]
    return rows


def reduction_checks():
    formulas = [[(1,2,3), (-1,-2,-3)], [(1,-2,3),(-2,3,-1)],
                list(product((1,-1),(2,-2),(3,-3)))]
    choices_checked = 0
    for formula in formulas:
        rows = one_exception(formula)
        true_words = {s for s in product(range(2),repeat=3)
                      if all(any(s[abs(l)-1] == (l>0) for l in c) for c in formula)}
        any_valid = False
        for choices in product(range(3), repeat=len(formula)):
            selected = {row[j] for j, row in zip(choices, formula)}
            w = {('F',0): 0, ('head',len(formula)): 1}
            for i, j in enumerate(choices):
                w.update({('head',i):1, ('zero',i):0, ('aux',i):int(j!=0)})
                w.update({('option',3*i+a): int(a==j) for a in range(3)})
            good = accepts(rows,w)
            assert good == all(-x not in selected for x in selected)
            any_valid |= good
            choices_checked += 1
        assert any_valid == bool(true_words)
        if len(formula)==2:
            sites = sorted({x for r in rows for x in r} - {('F',0), ('head',0)})
            for bits in product(range(2), repeat=len(sites)):
                w = {('F',0):0, ('head',0):1, **dict(zip(sites,bits))}
                if accepts(rows,w):
                    selected = {l for i,c in enumerate(formula) for j,l in enumerate(c)
                                if w['option',3*i+j]}
                    assert all(-l not in selected for l in selected)
                    assert all(any(w['option',3*i+j] for j in range(3)) for i in range(2))
    return choices_checked


def kempe_checks():
    tri = [((0,0),(1,0),(2,0)), ((1,1),(2,0),(3,1)), ((0,1),(3,0),(2,1))]
    literal = lambda i,s: ('lit',i,s)
    edges = set()
    for i in range(4):
        edges.add((literal(i,0),literal(i,1)))
        for s in (0,1):
            edges.add((literal(i,s), 'B'))
    edges.update([('B','F'),('F','T'),('T','B')])
    for i, row in enumerate(tri):
        priv = [('private',i,j) for j in range(3)]
        edges.update(combinations(priv, 2))
        edges.update((p,literal(*lit)) for p,lit in zip(priv,row))
    adj = defaultdict(set)
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    def literal_bits(w, r):
        return [w[i]^s for i,s in r]
    def color(w):
        col = {'F':0,'T':1,'B':2}
        col.update({literal(i,s): w[i]^s for i in range(4) for s in range(2)})
        for i,r in enumerate(tri):
            x = literal_bits(w,r)
            values = next(p for p in permutations(range(3)) if all(a!=b for a,b in zip(x,p)))
            col.update({('private',i,j):c for j,c in enumerate(values)})
        return col
    def swap(col, start, first, second):
        todo = [start]
        seen = set(todo)
        while todo:
            v = todo.pop()
            for z in adj[v]:
                if z not in seen and col[z] in (first,second):
                    seen.add(z)
                    todo.append(z)
        for v in seen:
            col[v] = second if col[v]==first else first
        assert all(col[a]!=col[b] for a,b in edges)
        return seen
    words = [w for w in product(range(2),repeat=4)
             if all(len(set(literal_bits(w,r)))==2 for r in tri)]
    tested = swaps = 0
    for a, b in product(words,repeat=2):
        col = color(a)
        for i,r in enumerate(tri):
            x,y = literal_bits(a,r),literal_bits(b,r)
            j,k = next((j,k) for j,k in combinations(range(3),2)
                       if x[j]!=x[k] and y[j]!=y[k])
            other = 3-j-k
            p = ('private',i,other)
            if col[p]!=2:
                assert len(swap(col,p,col[p],2))==2
                swaps += 1
        for i in range(4):
            if col[literal(i,0)]!=b[i]:
                block = swap(col,literal(i,0),0,1)
                assert not block.intersection(('T','F'))
                swaps += 1
        assert all(col[literal(i,0)]==b[i] for i in range(4))
        tested += 1
    return tested, swaps


if __name__ == '__main__':
    print('Directed marked two-route vs native words:', check_graphs())
    print('Long-cycle mark pairs and guarded private seeds:', dense_cycles(), guarded_seed())
    print('Trace closure vs full word search, positive witnesses:', trace_controls())
    print('One-exception literal selections:', reduction_checks())
    print('Target word pairs and Kempe moves:', kempe_checks())
