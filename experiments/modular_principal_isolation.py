"""Finite checks for cut-rank lifts, four synchronized Pfaffians, and restriction masks."""

from functools import lru_cache
from itertools import combinations, product
from random import Random

from quaternary_binary_line import terminal_pair
from quaternary_descent import augment
from terminal_pfaffian_minors import bits, mul as field_mul, pfaffian as field_pf


# a + b*w in the Eisenstein ring modulo eight, with w*w = -1-w.
def elt(a, b):
    return (a % 8) + 8 * (b % 8)


def parts(x):
    return x % 8, x // 8


def ring_product(x, y):
    a, b = parts(x)
    c, d = parts(y)
    return elt(a*c-b*d, a*d+b*c-b*d)


RING = range(64)
ADD = [[elt(x % 8 + y % 8, x // 8 + y // 8) for y in RING] for x in RING]
MUL = [[ring_product(x, y) for y in RING] for x in RING]
NEG = [elt(-(x % 8), -(x // 8)) for x in RING]
BAR = [elt(x % 8 - x // 8, -(x // 8)) for x in RING]


def reduce_field(x):
    a, b = parts(x)
    return (a % 2) + 2*(b % 2)


def accumulate(values, key, term):
    values[key] = ADD[values.get(key, 0)][term]


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub-1) & mask


def direct_pf(matrix):
    """Signed matching recursion taking the last available vertex as anchor."""
    @lru_cache(None)
    def minor(mask):
        vertices = list(bits(mask))
        if not vertices:
            return 1
        if len(vertices) % 2:
            return 0
        j = vertices[-1]
        value = 0
        for pos, i in enumerate(vertices[:-1]):
            term = MUL[matrix[i][j]][minor(mask ^ (1 << i) ^ (1 << j))]
            value = ADD[value][NEG[term] if pos % 2 else term]
        return value
    return minor


def skew_graph(n, rng):
    matrix = [[0]*n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        x = rng.randrange(64)
        matrix[i][j], matrix[j][i] = x, NEG[x]
    return matrix


def dot(a, b):
    total = 0
    for x, y in zip(a, b):
        total = ADD[total][MUL[x][y]]
    return total


def linear_map(row, transform, width):
    return [dot(row, [r[j] for r in transform]) for j in range(width)]


def signed_block(left, right, cross):
    return ([row + link for row, link in zip(left, cross)]
            + [[NEG[row[j]] for row in cross] + inside for j, inside in enumerate(right)])


def boundary_oracle(matrix, ports, width):
    """An independent boundary vector from bordered principal minors."""
    n = len(matrix)
    bordered = signed_block(matrix, [[0]*width for _ in range(width)], ports)
    minor = direct_pf(bordered)

    def state(mask):
        result = {}
        for port_set in range(1 << width):
            size = port_set.bit_count()
            val = minor(mask | (port_set << n))
            if (size*(size-1)//2) % 2:
                val = NEG[val]
            if val:
                result[port_set] = val
        return result
    return state


def wedge(rows):
    state = {0: 1}
    for row in rows:
        nxt = {}
        for mask, coefficient in state.items():
            for j, x in enumerate(row):
                bit = 1 << j
                if x and not mask & bit:
                    term = MUL[coefficient][x]
                    if (mask >> (j+1)).bit_count() % 2:
                        term = NEG[term]
                    accumulate(nxt, mask | bit, term)
        state = nxt
    return state


def join_words(cross, left_map, right_map):
    l, r = len(left_map), len(right_map)
    pairing = signed_block([[0]*l for _ in range(l)], [[0]*r for _ in range(r)], cross)
    minor = direct_pf(pairing)
    ports = left_map + right_map
    table = {}
    for a, b in product(range(1 << l), range(1 << r)):
        word = a | (b << l)
        result = {}
        for free in subsets(word):
            matched = word ^ free
            weight = minor(matched)
            if not weight:
                continue
            inv = sum((matched >> (j+1)).bit_count() for j in bits(free))
            if inv % 2:
                weight = NEG[weight]
            for out, val in wedge([ports[i] for i in bits(free)]).items():
                accumulate(result, out, MUL[weight][val])
        table[a,b] = {out: val for out,val in result.items() if val}
    return table


def single_join(a, b, table):
    values = {}
    for i, x in a.items():
        for j, y in b.items():
            for k, w in table[i,j].items():
                accumulate(values, k, MUL[MUL[x][y]][w])
    return {k:x for k,x in values.items() if x}


def shared_tensor(states):
    result = {}
    for state in states:
        for keys in product(state, repeat=4):
            vals = [state[k] for k in keys]
            prod0 = MUL[vals[0]][BAR[vals[1]]]
            prod1 = MUL[vals[2]][BAR[vals[3]]]
            accumulate(result, keys, MUL[prod0][prod1])
    return {k:x for k,x in result.items() if x}


def tensor_join(left, right, table):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            options = [table[i,j].items() for i,j in zip(a,b)]
            for terms in product(*options):
                keys, vals = zip(*terms)
                prod0 = MUL[vals[0]][BAR[vals[1]]]
                prod1 = MUL[vals[2]][BAR[vals[3]]]
                value = MUL[MUL[x][y]][MUL[prod0][prod1]]
                accumulate(result, keys, value)
    return {k:x for k,x in result.items() if x}


def full_tree_count(matrix, allowed):
    """Contract a balanced leaf tree in explicit coordinate ports (tiny inputs)."""
    n = len(matrix)
    def visit(indices):
        if len(indices) == 1:
            i = indices[0]
            return shared_tensor({choice:1} for choice in allowed[i])
        split = len(indices)//2
        left, right = indices[:split], indices[split:]
        # Below the root, keep the coordinate ports. At the root project
        # all remaining unmatched ports into the zero-dimensional space.
        parent_width = 0 if len(indices) == n else len(indices)
        embedding = [[int(i == j) for j in range(parent_width)] for i in range(len(indices))]
        cross = [[matrix[i][j] for j in right] for i in left]
        table = join_words(cross,embedding[:split],embedding[split:])
        return tensor_join(visit(left),visit(right),table)
    return visit(tuple(range(n))).get((0,0,0,0),0)


def check_full_trees():
    rng = Random(7713)
    triangle = [[int(i!=j) for j in range(3)] for i in range(3)]
    masks = [0, 2, 5, 7]
    checked = 0
    for labels in ([1,2,4],[6,2,3]):
        counts, _, _ = mask_counts(triangle,labels)
        base, delta = terminal_pair(triangle,labels)
        u = [v & 1 for v in labels] + [1]
        v = [v >> 1 for v in labels] + [1]
        for t in range(5):
            if t == 4:
                c = augment(base,u,v)
            else:
                finite = [[x ^ field_mul(t,y) for x,y in zip(a,b)]
                          for a,b in zip(base,delta)]
                c = [row+[0,0] for row in finite]+[[0]*6 for _ in range(2)]
            lifted = [[0]*6 for _ in range(6)]
            for i,j in combinations(range(6),2):
                x = c[i][j]
                y = elt((x & 1)+2*rng.randrange(4),(x >> 1)+2*rng.randrange(4))
                lifted[i][j], lifted[j][i] = y, NEG[y]
            for mask in masks:
                free = [(0,1) if mask >> j & 1 else (0,) for j in range(3)]
                free += [(0,1), (int(t == 4),), (int(t == 4),)]
                assert full_tree_count(lifted,free) == counts[mask][t]
                checked += 1
    return checked


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def check_cut_ranks():
    rng = Random(7311)
    total = 0
    seen = set()
    for n in range(2,10):
        for _ in range(20):
            split = rng.randint(1,n-1)
            graph = [[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                graph[i][j] = graph[j][i] = rng.randrange(2)
            count = 1 << n
            cross_rank = binary_rank(sum(x << j for j,x in enumerate(row[split:]))
                                     for row in graph[:split])
            pf = field_pf(graph)
            vals = [pf(k) for k in range(count)]
            for zeta in [False,True]:
                if zeta:
                    for j in range(n):
                        for mask in range(count):
                            if mask >> j & 1:
                                vals[mask] ^= vals[mask ^ (1 << j)]
                matrix = [sum(vals[a | (b << split)] << b for b in range(1 << (n-split)))
                          for a in range(1 << split)]
                assert binary_rank(matrix) == 1 << cross_rank
                total += 1
            seen.add(cross_rank)
    return total, sorted(seen)


def check_joins():
    rng = Random(341075)
    single = four = roots = 0
    for trial in range(24):
        nl, nr = rng.randint(2,3), rng.randint(2,3)
        wl, wr, wp = rng.randint(1,2), rng.randint(1,2), trial % 3
        randmat = lambda n,k: [[rng.randrange(64) for _ in range(k)] for _ in range(n)]
        lmat, rmat = skew_graph(nl,rng), skew_graph(nr,rng)
        lx, rx = randmat(nl,wl), randmat(nr,wr)
        p, q, m = randmat(wl,wp), randmat(wr,wp), randmat(wl,wr)
        cross = [[dot(linear_map(row,m,wr), col) for col in rx] for row in lx]
        parent = signed_block(lmat,rmat,cross)
        ports = ([linear_map(row,p,wp) for row in lx]
                 + [linear_map(row,q,wp) for row in rx])
        oracle = boundary_oracle(parent,ports,wp)
        left = boundary_oracle(lmat,lx,wl)
        right = boundary_oracle(rmat,rx,wr)
        table = join_words(m,p,q)
        for s in range(1 << (nl+nr)):
            a, b = s % (1 << nl), s >> nl
            assert single_join(left(a),right(b),table) == oracle(s)
            single += 1
        # Combine independently allowed subsets on both sides, with restrictions
        # selected before forming the four synchronized copies on each side.
        la = list(subsets(rng.randrange(1 << nl)))
        rb = list(subsets(rng.randrange(1 << nr)))
        t = tensor_join(shared_tensor(map(left,la)),shared_tensor(map(right,rb)),table)
        truth = shared_tensor(oracle(a | (b << nl)) for a in la for b in rb)
        assert t == truth
        four += 1
        if not wp:
            base = field_pf([[reduce_field(x) for x in row] for row in parent])
            count = sum(bool(base(a | (b << nl))) for a in la for b in rb)
            assert t.get((0,0,0,0),0) == count % 8
            roots += 1
    return single, four, roots


def mask_counts(graph, labels):
    """Five independently evaluated field Pfaffians, then a subset zeta transform."""
    n = len(labels)
    c0, delta = terminal_pair(graph,labels)
    forms = [field_pf([[x ^ field_mul(t,y) for x,y in zip(a,b)]
                        for a,b in zip(c0,delta)]) for t in range(4)]
    u = [label & 1 for label in labels] + [1]
    v = [label >> 1 for label in labels] + [1]
    infinity = field_pf(augment(c0,u,v))
    coeffs, discrepancy = [], []
    for ordinary in range(1 << n):
        even = ordinary | ((ordinary.bit_count() % 2) << n)
        f = [int(bool(poly(even))) for poly in forms]
        f.append(int(bool(infinity(even | (3 << (n+1))))))
        discrepancy.append(int(f[0] == 0 and f[1] == 1))
        assert sum(f) - 4*f[0] == 4*discrepancy[-1]
        coeffs.append(f)
    counts = [row.copy() for row in coeffs]
    exact = discrepancy.copy()
    for j in range(n):
        for mask in range(1 << n):
            if mask >> j & 1:
                lower = mask ^ (1 << j)
                counts[mask] = [x+y for x,y in zip(counts[mask],counts[lower])]
                exact[mask] += exact[lower]
    residues = [tuple(x % 8 for x in row) for row in counts]
    for row, count in zip(residues,exact):
        assert (sum(row)-4*row[0]) % 8 == 4*(count % 2)
    return residues, exact, counts


def in_module(target, generators, modulus=8):
    """Solve membership in a row module over Z/2^k by unit pivots and division."""
    goal = list(target)
    rows = [list(row) for row in generators]
    while modulus > 1 and any(goal):
        pivot = next(((i,j) for i,row in enumerate(rows)
                      for j,x in enumerate(row) if x % 2), None)
        if pivot is None:
            if any(value % 2 for value in goal):
                return False
            modulus //= 2
            goal = [value // 2 for value in goal]
            rows = [[value // 2 for value in row] for row in rows]
            continue
        i,j = pivot
        basis = rows.pop(i)
        inv = pow(basis[j],-1,modulus)
        def eliminate(row):
            factor = row[j]*inv
            return [(x-factor*y) % modulus for k,(x,y) in enumerate(zip(row,basis)) if k != j]
        goal = eliminate(goal)
        rows = [eliminate(row) for row in rows]
    return True


def five_mask_subset(masks, residues):
    masks = masks.copy()
    for mask in masks.copy():
        if in_module(residues[mask],[residues[other] for other in masks if other != mask]):
            masks.remove(mask)
    assert len(masks) <= 5
    return masks


def check_modules():
    rng = Random(84701)
    trials = 0
    for modulus in (2,4,8):
        for _ in range(50):
            d = rng.randrange(1,4)
            rows = [tuple(rng.randrange(modulus) for _ in range(d))
                    for _ in range(rng.randrange(6))]
            span = {(0,)*d}
            for row in rows:
                span = {tuple((x+k*y) % modulus for x,y in zip(v,row))
                        for v in span for k in range(modulus)}
            for goal in product(range(modulus),repeat=d):
                assert in_module(goal,rows,modulus) == (goal in span)
                trials += 1
    # Increasing generator orders force the greedy doubling method to retain
    # fifteen actual vectors before the final deletion of redundant generators.
    rows = [tuple(scale*int(i == j) for j in range(5))
            for scale in (4,2,1) for i in range(5)]
    assert all(not in_module(row,rows[:i]) for i,row in enumerate(rows))
    assert five_mask_subset(list(range(15)),rows) == list(range(10,15))
    return trials


def generators(residues):
    span = {(0,)*5}
    chosen = []
    for mask, row in enumerate(residues):
        if row in span:
            continue
        chosen.append(mask)
        span = {tuple((x+k*y) % 8 for x,y in zip(v,row)) for v in span for k in range(8)}
    assert len(chosen) <= 15 and set(residues) <= span
    reduced = five_mask_subset(chosen,residues)
    assert all(in_module(residues[mask],[residues[i] for i in reduced]) for mask in chosen)
    return reduced


def add_paths(graph, labels, attach):
    n = len(graph)
    matrix = [row + [0]*8 for row in graph] + [[0]*(n+8) for _ in range(8)]
    for i in range(4):
        v = n+2*i
        matrix[attach][v] = matrix[v][attach] = matrix[v][v+1] = matrix[v+1][v] = 1
    return matrix, labels + [0]*8


def ordinary_solver(graph, labels):
    for subset in range(1 << len(labels)):
        active = list(bits(subset))
        if any(sum(graph[i][j] for j in active) % 2 for i in active):
            continue
        val = 0
        for i in active:
            val ^= labels[i]
        if val == 1:
            return True
    return False


def check_restrictions():
    rng = Random(7142)
    instances = []
    for _ in range(12):
        n = rng.randrange(2,7)
        graph = [[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            graph[i][j] = graph[j][i] = rng.randrange(2)
        instances.append((graph,[rng.randrange(8) for _ in range(n)]))
    triangle = [[int(i!=j) for j in range(3)] for i in range(3)]
    for labels, answer in [([1,2,4],True),([6,2,3],False)]:
        original = mask_counts(triangle,labels)[2]
        for attach in range(3):
            graph, codes = add_paths(triangle,labels,attach)
            rows, exact, counts = mask_counts(graph,codes)
            assert rows[-1] == (0,)*5 and bool(exact[-1]) == answer
            expected = [16*x+32*y for x,y in zip(original[-1],original[7^(1<<attach)])]
            assert counts[-1] == expected
            instances.append((graph,codes))
    total_masks = max_generators = positive = 0
    for graph,labels in instances:
        rows, exact, _ = mask_counts(graph,labels)
        masks = generators(rows)
        answer = any((sum(rows[m])-4*rows[m][0]) % 8 == 4 for m in masks)
        assert answer == bool(exact[-1]) == ordinary_solver(graph,labels)
        positive += answer
        max_generators = max(max_generators,len(masks))
        total_masks += len(rows)
    return len(instances), total_masks, max_generators, positive


if __name__ == '__main__':
    for x in RING:
        norm = MUL[x][BAR[x]]
        assert norm < 8 and MUL[norm][norm] == int(reduce_field(x) != 0)
    print('norm-square identity: all 64 Eisenstein residues')
    print('individual joins, synchronized joins, zero-boundary checks:', check_joins())
    print('whole-tree synchronized pencil counts:', check_full_trees())
    print('cut-rank checks, attained cross ranks:', check_cut_ranks())
    print('module linear systems and fifteen-to-five reduction:',check_modules())
    print('terminal instances, ordinary masks, largest retained list, accepting:', check_restrictions())
