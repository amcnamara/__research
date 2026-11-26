"""Recover masked binary matrix-product constraints from unordered clauses and count them."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random


def rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            pos = vector.bit_length() - 1
            if pos not in pivots:
                pivots[pos] = vector
                break
            vector ^= pivots[pos]
    return len(pivots)


def connected(adjacency):
    unseen = set(adjacency)
    while unseen:
        root = unseen.pop()
        part = {root}
        stack = [root]
        while stack:
            pending = set(adjacency[stack.pop()]) & unseen
            unseen -= pending
            part.update(pending)
            stack.extend(pending)
        yield part


def gate_formula(entries, width, pins=()):
    """Each product and XOR chain has private outputs. Variable labels are randomized."""
    names = {}

    def name(key):
        if key not in names:
            names[key] = len(names) + 1
        return names[key]

    clauses = []
    for edge, target in entries.items():
        i, j = edge
        leaves = []
        for h in range(width):
            a, b = name(('a', i, h)), name(('b', j, h))
            z = name(('p', i, j, h))
            clauses.extend([(-a, -b, z), (a, -z), (b, -z)])
            leaves.append(z)
        acc = leaves[0]
        for h, val in enumerate(leaves[1:]):
            nxt = name(('s', i, j, h))
            for assignment in product((0, 1), repeat=3):
                if sum(assignment) % 2:
                    clauses.append(tuple(-v if bit else v for v, bit in zip((acc, val, nxt), assignment)))
            acc = nxt
        clauses.append((acc if target else -acc,))
    for side, site, coord, bit in pins:
        var = names[side, site, coord]
        clauses.append((var if bit else -var,))
    rng = Random(8471)
    labels = list(range(1, len(names) + 1))
    rng.shuffle(labels)
    clauses = [tuple((1 if v > 0 else -1) * labels[abs(v)-1] for v in clause) for clause in clauses]
    rng.shuffle(clauses)
    return clauses


def recover(clauses):
    """Recognize the connected edge-labelled product grammar; reject unconsumed syntax."""
    by_scope = defaultdict(set)
    for clause in clauses:
        scope = frozenset(map(abs, clause))
        if len(scope) != len(clause):
            raise ValueError('non-simple clause')
        by_scope[scope].add(frozenset(clause))
    products = {}
    inputs = set()
    parity_rows = []
    units = {}
    for scope in list(by_scope):
        if len(scope) != 3:
            continue
        actual = by_scope.pop(scope)
        if len(actual) == 4:
            phases = {sum(x < 0 for x in cl) % 2 for cl in actual}
            if len(phases) != 1:
                raise ValueError('incomplete parity relation')
            parity_rows.append((scope, 1 - phases.pop()))
            continue
        if len(actual) != 1:
            raise ValueError('unexpected ternary scope')
        clause = actual.pop()
        pos = [x for x in clause if x > 0]
        if len(pos) != 1:
            raise ValueError('unrecognized product')
        z = pos[0]
        pair = tuple(sorted(-x for x in clause if x < 0))
        if z in products:
            raise ValueError('duplicate product wire')
        products[z] = pair
        inputs.update(pair)
        for x in pair:
            if by_scope.pop(frozenset((x, z)), None) != {frozenset((x, -z))}:
                raise ValueError('incomplete product')
    for scope, clauses_at_scope in by_scope.items():
        if len(scope) != 1 or len(clauses_at_scope) != 1:
            raise ValueError('unconsumed clause')
        literal = next(iter(next(iter(clauses_at_scope))))
        units[abs(literal)] = int(literal > 0)
    if inputs & set(products):
        raise ValueError('product nesting')
    pin = {x: units[x] for x in inputs & units.keys()}
    parity_rows.extend((frozenset([x]), bit) for x, bit in units.items() if x not in inputs)
    adj = defaultdict(set)
    for variables, _ in parity_rows:
        if variables & inputs:
            raise ValueError('input wire in parity circuit')
        for x in variables:
            adj[x].update(variables - {x})
    cells = []
    for part in connected(adj):
        internal = sorted(part - products.keys())
        leaves = sorted(part & products.keys())
        if not leaves:
            raise ValueError('empty cell')
        order = {v: i for i, v in enumerate(leaves + internal)}
        equations = {}
        for variables, bit in parity_rows:
            if not variables <= part:
                continue
            row = sum(1 << (1 + order[x]) for x in variables) | bit
            while row.bit_length() - 1 in equations:
                row ^= equations[row.bit_length() - 1]
            if row:
                equations[row.bit_length()-1] = row
        low = [v for i, v in equations.items() if i <= len(leaves)]
        if len(equations) != len(internal)+1 or len(low) != 1 or low[0] >> 1 != (1 << len(leaves))-1:
            raise ValueError('cell is not one parity with unique internal values')
        cells.append((leaves, low[0] & 1))
    if set(products) != {z for leaves, _ in cells for z in leaves}:
        raise ValueError('unused product')
    graph = defaultdict(set)
    incident = defaultdict(set)
    for cell, (leaves, _) in enumerate(cells):
        for z in leaves:
            a, b = products[z]
            graph[a].add(b)
            graph[b].add(a)
            incident[a].add(cell)
            incident[b].add(cell)
    coords = list(connected(graph))
    if not coords:
        raise ValueError('empty network')
    sides = {}
    starts = [next(iter(coords[0]))]
    sides[starts[0]] = 0
    while starts:
        v = starts.pop()
        for u in graph[v]:
            if u not in sides:
                sides[u] = sides[v] ^ 1
                starts.append(u)
            if sides[u] == sides[v]:
                raise ValueError('nonbipartite')
    base = {frozenset(incident[x]): x for x in coords[0]}
    if len(base) != len(coords[0]):
        raise ValueError('ambiguous isolated-edge component')
    indexed = {}
    for h, comp in enumerate(coords):
        if {frozenset(incident[x]) for x in comp} != set(base) or len(comp) != len(base):
            raise ValueError('different coordinate graphs')
        for x in comp:
            indexed[x] = base[frozenset(incident[x])], h
    table = {}
    for leaves, bit in cells:
        endpoints = []
        hs = set()
        for z in leaves:
            (x, h), (y, j) = (indexed[v] for v in products[z])
            if h != j or sides[x] == sides[y]:
                raise ValueError('coordinate mismatch')
            hs.add(h)
            endpoints.append((x, y) if sides[x] == 0 else (y, x))
        if len(set(endpoints)) != 1 or len(leaves) != len(coords) or len(hs) != len(coords):
            raise ValueError('nonmatching cell')
        if endpoints[0] in table:
            raise ValueError('duplicate observation')
        table[endpoints[0]] = bit
    return table, len(coords), {indexed[x]: val for x, val in pin.items()}


def laminar_count(table, width):
    """Return None on a crossing row pair. Empty rows and columns are omitted."""
    rows = sorted({i for i, _ in table})
    support = {i: {j for u, j in table if u == i} for i in rows}
    for u, v in combinations(rows, 2):
        if support[u] & support[v] and support[u]-support[v] and support[v]-support[u]:
            return None
    order = sorted(rows, key=lambda i: (-len(support[i]), i))
    children = defaultdict(list)
    ancestors = {}
    finish = {}
    for idx, i in enumerate(order):
        ancestors[i] = [p for p in order[:idx] if support[i] <= support[p]] + [i]
        parent = ancestors[i][-2] if len(ancestors[i]) > 1 else None
        children[parent].append(i)
        for j in support[i]:
            finish[j] = i

    @lru_cache(None)
    def extend(i, old):
        path = ancestors[i]
        vectors = [sum(table[u,j] << k for k, u in enumerate(path)) for j in support[i]]
        projected = rank(x % (1 << (len(path)-1)) for x in vectors)
        dimension = rank(vectors)
        if projected > old:
            return 0
        endings = sum(finish[j] == i for j in support[i])
        answer = 0
        for r, ways in [(old, (1 << (old-projected)) if dimension == projected else 0),
                        (old+1, (1 << width)-(1 << old))]:
            if not ways or r > width:
                continue
            ways <<= (width-r)*endings
            for child in children[i]:
                ways *= extend(child, r)
            answer += ways
        return answer

    result = 1
    for root in children[None]:
        result *= extend(root, 0)
    return result


def enumerate_factors(table, width):
    """Independent reference: enumerate every left matrix and test all single right vectors."""
    rows = sorted({i for i, _ in table})
    cols = {j for _, j in table}
    weights = range(1 << width)
    answer = 0
    for left in product(weights, repeat=len(rows)):
        count = 1
        for j in cols:
            options = sum(all((a & b).bit_count() % 2 == table[i,j] for i,a in zip(rows,left)
                              if (i,j) in table) for b in weights)
            count *= options
        answer += count
    return answer


def check():
    count = 0
    for targets in product(range(2), repeat=6):
        for pattern in [[(i,j) for i in range(2) for j in range(3)],
                        [(0,0),(0,1),(0,2),(1,0),(1,1),(2,2)]]:
            table = dict(zip(pattern, targets))
            for k in range(1,4):
                got, width, pins = recover(gate_formula(table, k))
                assert not pins and width == k
                expected = enumerate_factors(table, k)
                ways = [laminar_count(got,k), laminar_count({(j,i):c for (i,j),c in got.items()}, k)]
                assert expected in ways and all(x is None or x == expected for x in ways)
                count += 1
    print('shuffled formula reconstructions and end-to-end positive counts', count)
    for k in [2,4,7]:
        n = 2*k
        table = {(i,j): int(i == j) for i in range(n) for j in range(n)}
        assert laminar_count(table,k) == 0
        for i in range(k,n):
            table[i,i] = 0
        order_gl = 1
        for j in range(k):
            order_gl *= (1 << k) - (1 << j)
        assert laminar_count(table,k) == order_gl
        print('rank obstruction / exact full-rank orbit', k, 0, order_gl)
    # One bit per factor: an all-ones full observation has exactly one assignment.
    for n in [4,8,20]:
        table = {(i,j): 1 for i in range(n) for j in range(n)}
        assert laminar_count(table,1) == 1
        table[0,0] = 0
        assert laminar_count(table,1) == 0
    print('growing one-witness controls', (4,8,20))


if __name__ == '__main__':
    check()
