"""Check local repair modes and three-hole exact covers against enumeration."""

from collections import Counter, defaultdict, deque
from itertools import combinations, combinations_with_replacement, product
from random import Random
import shutil
import subprocess


def components(edges):
    graph = defaultdict(set)
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    colors = {}
    parts = []
    for v in graph:
        if v in colors:
            continue
        stack = [v]
        colors[v] = 0
        sides = [[], []]
        while stack:
            i = stack.pop()
            sides[colors[i]].append(i)
            for j in graph[i]:
                if j not in colors:
                    colors[j] = 1 - colors[i]
                    stack.append(j)
                elif colors[j] == colors[i]:
                    return None
        parts.append(sides)
    return parts


def local_clauses(edges, mode=None):
    parts = components(edges)
    vertices = sorted({i for e in edges for i in e})
    if mode == 0 or parts is None:
        assert mode != 1 or parts is not None
        return [(-i, -i) for i in vertices]
    clauses = [(-a, -b) for a, b in edges]
    if mode == 1:
        return clauses + list(edges)
    assert len(parts) == 1
    for side in parts[0]:
        for i in side[1:]:
            clauses.extend([(-i, side[0]), (i, -side[0])])
    return clauses


def two_sat(n, clauses):
    graph = defaultdict(set)
    rev = defaultdict(set)
    for a, b in clauses:
        for i, j in ((-a, b), (-b, a)):
            graph[i].add(j)
            rev[j].add(i)
    literals = list(range(1, n + 1)) + list(range(-n, 0))
    order = []
    seen = set()

    def visit(i):
        if i not in seen:
            seen.add(i)
            for j in graph[i]:
                visit(j)
            order.append(i)

    for i in literals:
        visit(i)
    groups = {}
    for i in reversed(order):
        if i not in groups:
            stack = [i]
            groups[i] = len(groups)
            while stack:
                v = stack.pop()
                for u in rev[v]:
                    if u not in groups:
                        groups[u] = groups[i]
                        stack.append(u)
    if any(groups[i] == groups[-i] for i in range(1, n + 1)):
        return None
    solution = {i for i in range(1, n + 1) if groups[i] > groups[-i]}
    assert all(any((abs(i) in solution) == (i > 0) for i in c) for c in clauses)
    return solution


def repair(rows, packing):
    n = len(rows)
    assert set(i for row in rows for i in row) == set(range(1, n + 1))
    assert all(d == 3 for d in Counter(i for row in rows for i in row).values())
    holes = []
    bundles = defaultdict(list)
    for row in rows:
        hits = set(row) & packing
        assert len(hits) <= 1
        if not hits:
            holes.append(row)
        else:
            p, = hits
            bundles[p].append(tuple(i for i in row if i != p))
    assert len(holes) == 3
    ambiguous = []
    always = []
    for p, edges in bundles.items():
        parts = components(edges)
        if parts and len(parts) >= 2:
            ambiguous.append(p)
        else:
            always += local_clauses(edges)
    for modes in product(range(2), repeat=len(ambiguous)):
        common = list(always)
        for p, mode in zip(ambiguous, modes):
            common += local_clauses(bundles[p], mode)
        for picks in product(*holes):
            units = [(i if i == pick else -i,) * 2
                     for row, pick in zip(holes, picks) for i in row]
            word = two_sat(n, common + units)
            if word is None:
                continue
            word -= packing
            word.update(p for p, edges in bundles.items()
                        if not any(a in word or b in word for a, b in edges))
            assert all(len(set(row) & word) == 1 for row in rows)
            return word, len(ambiguous)
    return None, len(ambiguous)


def local_check():
    # Normalize vertices so unused ones have no effect on the free local relation.
    count = Counter()
    for edges in combinations_with_replacement(combinations(range(1, 7), 2), 3):
        vertices = sorted({i for edge in edges for i in edge})
        words = [sum(1 << i for i in subset) for k in range(len(vertices) + 1)
                 for subset in combinations(vertices, k)]
        valid = {w for w in words if {sum(w >> i & 1 for i in e) for e in edges}
                 in ({0}, {1})}
        closed = all(((a & b) | (b & c) | (a & c)) in valid
                     for a, b, c in combinations(valid, 3))
        parts = components(edges)
        assert closed == (parts is None or len(parts) == 1)
        if closed:
            cnf = local_clauses(edges)
            assert valid == {w for w in words if all(any(bool(w >> abs(i) & 1) ==
                                           (i > 0) for i in c) for c in cnf)}
        count['bijunctive' if closed else 'ambiguous'] += 1
    return dict(count)


def exhaustive(rows):
    n = len(rows)
    incidence = [sum(1 << j for j, row in enumerate(rows) if i in row)
                 for i in range(n + 1)]
    packings = []
    perfect = False
    for k in (n // 3 - 1, n // 3):
        for sub in combinations(range(1, n + 1), k):
            cover = 0
            for i in sub:
                cover |= incidence[i]
            if cover.bit_count() == 3 * k:
                if k == n // 3:
                    perfect = True
                else:
                    packings.append(set(sub))
    return perfect, packings


def random_check(rng):
    count = Counter()
    seen = set()
    for n in (6, 9, 12):
        for _ in range(450):
            groups = [list(range(1, n + 1)) for _ in range(3)]
            for group in groups:
                rng.shuffle(group)
            rows = list(zip(*groups))
            if any(len(set(row)) < 3 for row in rows):
                continue
            good, packing = exhaustive(rows)
            if not packing:
                continue
            answer, r = repair(rows, rng.choice(packing))
            assert (answer is not None) == good
            count['YES' if good else 'NO'] += 1
            seen.add(r)
    return dict(count), sorted(seen)


def base(positive):
    columns = [(0,1,2), (0,1,3), (0,4,5), (1,4,5), (2,3,4), (2,3,5)]
    if positive:
        columns = [tuple((i + j) % 6 for j in range(3)) for i in range(6)]
    return [tuple(i + 1 for i, col in enumerate(columns) if j in col)
            for j in range(6)], {1}


def wire(rows, packing, width):
    # B has left/right vertex sets Z_width^2 and edges to self, +east, +north.
    # Contracting the self-edge matching produces a toroidal grid.
    order = width ** 2
    n = len(rows)
    triples = []
    for i in range(order):
        a, b = divmod(i, width)
        for j in (i, ((a + 1) % width) * width + b, a * width + (b + 1) % width):
            triples.append((n + 1 + i, n + 1 + order + i, n + 1 + 2 * order + j))
    x = next(i for i in rows[0] if i not in packing)
    y = triples[0][-1]
    joined = list(rows)
    joined[0] = tuple(y if i == x else i for i in rows[0])
    triples[0] = (*triples[0][:2], x)
    return joined + triples, packing | set(range(n + 1, n + order + 1))


def girth(adj):
    best = len(adj) + 1
    for root in adj:
        distance = {root: 0}
        parent = {root: None}
        queue = deque([root])
        while queue:
            a = queue.popleft()
            for b in adj[a]:
                if b not in distance:
                    distance[b] = distance[a] + 1
                    parent[b] = a
                    queue.append(b)
                elif parent[a] != b:
                    best = min(best, 1 + distance[b] + distance[a])
    return best


def exchange_test():
    # Each deleted column of a regular bipartite graph leaves three holes.
    # Witness M = the rest of that shore, W = the entire opposite shore.
    # Add a third incidence to each point to obtain three alternatives per row.
    out = []
    for width in range(3, 12):
        p = width ** 2
        rows = []
        for i in range(p):
            a, b = divmod(i, width)
            js = (i, ((a + 1) % width) * width + b, a * width + (b + 1) % width)
            for t, j in enumerate(js):
                rows.append((i + 1, p + j + 1, 2*p + (i + t) % p + 1))
        packing = set(range(2, p + 1))
        target = set(range(p + 1, 2*p + 1))
        removed, added = packing - target, target - packing
        k = len(removed)
        graph = defaultdict(list)
        raw = defaultdict(list)
        for j, row in enumerate(rows, 1):
            for i in row:
                raw[-j].append(i)
                raw[i].append(-j)
            old, new = removed.intersection(row), added.intersection(row)
            assert len(new) == 1
            if old:
                a, b = old.pop(), new.pop()
                graph[a].append(b)
                graph[b].append(a)
        assert len(removed | added) == 2*k + 1
        assert sum(map(len, graph.values())) == 6*k
        assert girth(graph)*2 >= girth(raw)
        out.append((k, girth(graph)))
    return out


def ring_checks(rng):
    """Test the punctured ring and the printed source satellite constraints."""
    solver = shutil.which("z3")
    assert solver, "The ring cross-check uses the z3 executable."
    cases = 0
    for length, sheets in ((3, 1), (4, 2), (7, 3), (12, 9)):
        def index(block, i, s):
            return 1 + (block * length + i) * sheets + s

        rows = []
        root_neighbors = {}
        for i in range(length):
            for j in range(3):
                perms = []
                for _ in range(3):
                    perm = list(range(sheets))
                    rng.shuffle(perm)
                    perms.append(perm)
                for s in range(sheets):
                    row = [index(0, (i + j) % length, perms[0][s]),
                           index(1, i, perms[1][s]), index(2, i, perms[2][s])]
                    if i == j == 0:
                        root_neighbors[row[0]] = len(rows)
                    rows.append(row)
        n = 3 * length * sheets
        counts = Counter(i for row in rows for i in row)
        assert len(counts) == n and set(counts.values()) == {3}
        inbound = []
        for s in range(sheets):
            root = index(0, 0, s)
            t, a, b = (n + 3*s + q for q in (1, 2, 3))
            inbound.append(t)
            rows[root_neighbors[root]][0] = t
            rows.extend(((root, a, b), (t, a, b), (t, a, b)))
        terms = ["(set-logic QF_FD)"]
        terms.extend(f"(declare-const x{i} Bool)" for i in range(1, n + 3*sheets + 1))
        for row in rows:
            args = " ".join(f"x{i}" for i in row)
            terms.extend((f"(assert (or {args}))", f"(assert ((_ at-most 1) {args}))"))
        for value in (0, 1):
            def literal(i, bit):
                return f"x{i}" if bit else f"(not x{i})"

            terms.append("(push)")
            terms.extend(f"(assert {literal(i, value)})" for i in inbound)
            terms.append("(check-sat)")
            changes = " ".join(literal(index(0, i, s), 1-value)
                              for i in range(length) for s in range(sheets))
            terms.extend((f"(assert (or {changes}))", "(check-sat)", "(pop)"))
        command = subprocess.run([solver, "-in"], input="\n".join(terms), text=True,
                                 capture_output=True, check=True)
        assert command.stdout.split() == ["sat", "unsat", "sat", "unsat"]
        cases += 4
    return cases


if __name__ == '__main__':
    print('pinned ring-cover solver comparisons', ring_checks(Random(371)))
    print('local bundles', local_check())
    print('random independent comparisons', random_check(Random(290832)))
    print('exchange graphs (removed triples, girth)', exchange_test())
    for val in (False, True):
        base_rows, pack = base(val)
        for width in (3, 5, 10):
            rows, packing = wire(base_rows, pack, width)
            answer, r = repair(rows, packing)
            assert (answer is not None) == val and r <= 1
            print('torus', val, width, len(rows), r)
