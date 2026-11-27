"""Finite path, minimax, and physical pin controls for planar partial packings."""

from collections import Counter
from heapq import heappop, heappush
from itertools import combinations, permutations, product


def pin_table():
    least = {}
    packing_count = 0
    for left, right in product(range(2), repeat=2):
        costs = []
        for z,p,w,y in product(range(2), repeat=4):
            scores = (left+right+z, p+z+w, p+w+y, p+y+z)
            boundary = (left == right)
            assert sum(k != 1 for k in scores) >= boundary
            if max(scores) <= 1:
                assert scores.count(0) >= boundary
                costs.append(scores.count(0))
                packing_count += 1
        least[left,right] = min(costs, default=None)
    assert least == {(0,0): 1, (0,1): 0, (1,0): 0, (1,1): None}
    return packing_count


def wall(s):
    n = 4*s*s
    edges = []
    left = set()
    for r,c in product(range(s), repeat=2):
        start = 4*(s*r+c)
        for d in range(4):  # N,E,S,W
            edges.append((start+d, start+(d+1)%4))
            if (r+c+d) % 2:
                left.add(start+d)
        if r+1 < s:
            edges.append((start+2, start+4*s))
        if c+1 < s:
            edges.append((start+1, start+7))
    assert all((i in left) != (j in left) for i,j in edges)
    assert max(Counter(v for e in edges for v in e).values()) <= 3
    return n, left, edges


def native(n, edges):
    rows = []
    fixed = set()
    for j,(u,v) in enumerate(edges):
        z,p,w,y = range(n+4*j,n+4*j+4)
        rows.extend([(u,v,z), (p,z,w), (p,w,y), (p,y,z)])
        fixed.add(p)
    assert all(len(set(row)) == 3 for row in rows)
    assert max(Counter(v for row in rows for v in row).values()) <= 3
    return rows, fixed


def overlay_path(rows, start, end, order):
    left, right = start-end, end-start
    assert set(order) == left | right
    edges = []
    for row in rows:
        a, = start.intersection(row)
        b, = end.intersection(row)
        if a != b:
            edges.append((a,b))
    deg = Counter(v for e in edges for v in e)
    delta = max(deg.values(), default=0)
    neighbors = {b: set() for b in right}
    for a,b in edges:
        neighbors[b].add(a)
    current = set(start)
    prefix = set()
    peak = width = steps = 0

    def holes():
        counts = [sum(v in current for v in row) for row in rows]
        assert max(counts) <= 1
        return counts.count(0)

    for i in order:
        prefix.add(i)
        if i in left:
            current.remove(i)
            peak = max(peak, holes())
            steps += 1
        for b in right & prefix - current:
            if neighbors[b] <= prefix:
                current.add(b)
                peak = max(peak, holes())
                steps += 1
        boundary = set()
        for u,v in edges:
            if (u in prefix) != (v in prefix):
                boundary.add(u if u in prefix else v)
        width = max(width, len(boundary))
        assert holes() <= 2*delta*len(boundary)
    assert current == end and steps == len(order) and peak <= 2*delta*width+delta
    return peak, width


def balanced_wall_control(s):
    n, _, edges = wall(s)
    checked = 0
    best = len(edges)
    for selected in combinations(range(n), n//2):
        ones = set(selected)
        b = sum((i in ones) != (j in ones) for i,j in edges)
        boxes = [sum(4*k+d in ones for d in range(4)) for k in range(s*s)]
        reps = [x >= 2 for x in boxes]
        grid_cut = sum(reps[i] != reps[i+1] for i in range(s*s) if i%s < s-1)
        grid_cut += sum(reps[i] != reps[i+s] for i in range(s*s-s))
        minorities = sum(min(x,4-x) for x in boxes)
        internal = sum((i in ones) != (j in ones) for i,j in edges if i//4 == j//4)
        assert minorities <= internal and grid_cut <= b
        assert abs(4*sum(reps)-n//2) <= minorities
        assert b >= s
        best = min(best,b)
        checked += 1
    return checked,best


def exact_barrier(s):
    n,left,edges = wall(s)
    masks = [(1<<i)|(1<<j) for i,j in edges]
    start = sum(1<<i for i in left)
    end = ((1<<n)-1)^start
    queue = [(0,start)]
    best = {start: 0}
    while queue:
        value, state = heappop(queue)
        if value != best[state]:
            continue
        if state == end:
            return value
        for i in range(n):
            other = state ^ (1<<i)
            if any(other & e == e for e in masks):
                continue
            vacancies = sum(not (e & other) for e in masks)
            nxt = max(value,vacancies)
            if other not in best or nxt < best[other]:
                best[other] = nxt
                heappush(queue,(nxt,other))
    raise AssertionError('disconnected')


def grid_controls(s):
    full = (1<<(s*s))-1
    horizontal = sum(1<<i for i in range(s*s) if i%s < s-1)
    vertical = full >> s
    best = s*s
    for mask in range(full+1):
        if min(mask.bit_count(), (full ^ mask).bit_count())*4 <= s*s:
            continue
        cut = ((mask ^ (mask>>1)) & horizontal).bit_count()
        cut += ((mask ^ (mask>>s)) & vertical).bit_count()
        best = min(best,cut)
    assert best >= s
    return best


def attachment_control():
    # Enumerate only conditioned boundary and equality bits. The zero sites
    # have the independently verified, unique perfect pin (0,1,0,0).
    for guard, copy, port in product(range(2), repeat=3):
        completions = sum(guard+d == copy+d == copy+f == port+f == 1
                          for d,f in product(range(2), repeat=2))
        assert completions == int(guard == copy == port)


def marked_nearby():
    rows = [(0,1,2), (3,2,4), (3,5,6)]
    start = {0,3}
    valid = lambda w: all(len(w.intersection(r)) == 1 for r in rows)
    actual = [set(v for v,b in enumerate(bits) if b) for bits in product(range(2), repeat=7)]
    actual = [w for w in actual if valid(w)]
    near = [{u for r in rows if i in r for u in r if u != i} for i in range(7)]
    cases = 0
    for g in range(7):
        # A spanning-tree walk generates exactly these connected rooted sets
        # within the size bound; keep just one copy of each here.
        sets = {frozenset([g])}
        found = False
        for k in range(1,6):
            found |= any(valid(start ^ sites) for sites in sets)
            assert found == any(g in (w ^ start) and len(w ^ start) <= k for w in actual)
            sets = {sites | {new} for sites in sets for v in sites for new in near[v]-sites}
            cases += 1
    return cases


if __name__ == '__main__':
    print('Edge-disk physical fillings:', pin_table(), 'valid packings out of 64 words')
    attachment_control()
    print("Marked small-support comparisons:", marked_nearby())
    # Parallel overlay rows, a common selected site, and fixed private sites.
    edges = [(i,(i+1)%6) for i in range(6)] + [(0,1)]
    rows, fixed = native(6,edges)
    rows.append((101,102,103))
    fixed.add(101)
    left = fixed | {0,2,4}
    right = fixed | {1,3,5}
    for order in permutations(range(6)):
        overlay_path(rows,left,right,order)
    print('Checked 720 prefix orders with parallel edges and a common covered row')
    for s in (1,2):
        cases, minimum = balanced_wall_control(s)
        barrier = exact_barrier(s)
        assert barrier >= minimum >= s
        print(f'Wall side {s}: {cases:,} balanced phase sets, minimum boundary {minimum}, '
              f'exact one-site barrier {barrier}')
    print('Balanced base-grid minimum cuts for sides 2,3,4:', [grid_controls(s) for s in (2,3,4)])
    for s in (2,3,5):
        n,left,edges = wall(s)
        rows,fixed = native(n,edges)
        peak,width = overlay_path(rows,fixed|left,fixed|(set(range(n))-left),range(n))
        print(f'Native sweep side {s}: {peak} vacancies at peak with vertex frontier {width}')
