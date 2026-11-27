"""Exact matching and radial controls for single-strand partial face evidence."""

from collections import defaultdict
from itertools import combinations, permutations, product

from face_score_rank import edge, matchings, neighbors, components


HEX = [(i, (i+1) % 6, 6+(i+1) % 6, 6+i) for i in range(6)]
HEX = [HEX[0], tuple(range(6)), HEX[5], *HEX[1:5], tuple(range(6, 12))]
NEUTRAL = [(0,1,4), (1,0,3,2), (5,3,0,4,7,6), (7,4,1,2,8,9),
           (3,2,8,5), (6,5,8,9), (6,7,9)]


def geometry(faces):
    dual = defaultdict(list)
    for i, f in enumerate(faces):
        assert len(set(f)) == len(f)
        for u, v in zip(f, f[1:] + f[:1]):
            dual[edge(u,v)].append(i)
    vs = set(v for pair in dual for v in pair)
    assert len(vs) - len(dual) + len(faces) == 2
    assert all(len(ends) == 2 for ends in dual.values())
    assert all(len(ns) == 3 for ns in neighbors(dual, vs).values())
    return vs, dual


def trace(faces, cap=None):
    vs, dual = geometry(faces)
    corners = {(v,f) for f, boundary in enumerate(faces) for v in boundary if v != cap}
    adjacency = {x: [] for x in corners}
    for (u,v), (f,g) in dual.items():
        if cap in (u,v):
            continue
        for x, y in [((u,f),(v,g)), ((u,g),(v,f))]:
            adjacency[x].append(y)
            adjacency[y].append(x)
    labels, paths, loops = {}, set(), 0
    for start in sorted(corners):
        if start in labels:
            continue
        todo = [start]
        group = []
        while todo:
            x = todo.pop()
            if x not in labels:
                labels[x] = start
                group.append(x)
                todo.extend(adjacency[x])
        ends = frozenset(x for x in group if len(adjacency[x]) == 1)
        if ends:
            assert len(ends) == 2
            paths.add(ends)
        else:
            loops += 1
    return labels, paths, loops


def local_table(faces, cap, ports, pins):
    vs, dual = geometry(faces)
    adj = neighbors(dual, vs)
    for a,b in combinations(vs,2):
        left = vs - {a,b}
        assert components([e for e in dual if left.issuperset(e)], left) == 1
    table = defaultdict(list)
    for chosen in [(p,) for p in ports] + [tuple(ports)]:
        for m in matchings(adj, vs - {cap, *chosen}):
            word = [sum(f in dual[e] for e in m) % 2 for f in range(len(faces))]
            if all(word[f] == target for f,target in pins.items()):
                table[chosen].append(sum(b << f for f,b in enumerate(word)))
    return dict(table)


def chamber(faces, cap, ports, tests, expected, pairs):
    assert local_table(faces, cap, ports, tests) == expected
    corners, paths, loops = trace(faces, cap)
    assert paths == {frozenset(pair) for pair in pairs}
    assert loops == 0 and len(corners) == sum(map(len, faces)) - 3


def insert(faces, at, ports, piece, cap):
    """Map unchanged host faces to their enlarged boundaries, preserving face indices."""
    fresh = max(v for f in faces for v in f) + 1
    internal = [f for f in range(len(piece)) if cap not in piece[f]]
    arcs = {}
    for f, bound in enumerate(piece):
        if cap in bound:
            k = bound.index(cap)
            path = bound[k+1:] + bound[:k]
            arcs[(path[0], path[-1])] = path, f
            arcs[(path[-1], path[0])] = path[::-1], f
    where, new = {}, []
    for f, boundary in enumerate(faces):
        if at not in boundary:
            new.append(boundary)
        else:
            ix = boundary.index(at)
            ends = ports[boundary[ix-1]], ports[boundary[(ix+1) % len(boundary)]]
            path, local = arcs[ends]
            where[local] = f
            new.append(boundary[:ix] + tuple(fresh+p for p in path) + boundary[ix+1:])
    for f in internal:
        where[f] = len(new)
        new.append(tuple(fresh+p for p in piece[f]))
    aliases = {edge(at, old):edge(old, fresh+p) for old,p in ports.items()}
    return new, where, aliases


def octahedron_source():
    """Eight clauses (cube corners), six variables (signed coordinate axes)."""
    p = lambda c,i: 8 + 3*c + i
    faces, forbidden = [], []
    for axis, sign in product(range(3), range(2)):
        j,k = [i for i in range(3) if i != axis]
        order = [(0,0),(0,1),(1,1),(1,0)]
        ring = tuple(p((sign<<axis) + (a<<j) + (b<<k),axis) for a,b in order)
        faces.append(ring)
        forbidden.append(edge(*ring[:2]))
    for c in range(8):
        for j in range(3):
            q = c ^ (1 << j)
            if c < q:
                x,y = [i for i in range(3) if i != j]
                faces.append((c,p(c,x),p(q,x),q,p(q,y),p(c,y)))
    return faces, forbidden


def square_control(faces, bans):
    vs, dual = geometry(faces)
    solutions = set()
    raw = 0
    for m in matchings(neighbors(dual,vs), vs):
        if any(sum(f in dual[e] for e in m) % 2 for f in range(6)):
            continue
        raw += 1
        if any(e in m for e in bans):
            continue
        word = tuple(int(all(edge(c, 8+3*c+(f//2)) in m
                             for c in range(8) if (c >> (f//2)) & 1 == f%2)) for f in range(6))
        assert word not in solutions
        solutions.add(word)
    old = {w for w in product(range(2), repeat=6)
           if all(sum(w[2*i+((c >> i) & 1)] for i in range(3)) == 1 for c in range(8))}
    assert old == solutions and len(old) == 3 and raw == 48


def test_rainbow(faces):
    vs, _ = geometry(faces)
    strands, _, k = trace(faces)
    names = set(strands.values())
    coloring = {v:{strands[(v, f)] for f,ring in enumerate(faces) if v in ring} for v in vs}
    # Enumerate all partitions for this finite example and check the proof's margin.
    def partitions(items):
        if not items:
            yield []
        else:
            for blocks in partitions(items[1:]):
                yield [{items[0]}] + blocks
                for j,b in enumerate(blocks):
                    yield blocks[:j]+[b | {items[0]}]+blocks[j+1:]
    for blocks in partitions(sorted(names)):
        if len(blocks) >= 2:
            mixed = sum(sum(bool(b & row) for b in blocks) >= 2 for row in coloring.values())
            assert mixed >= len(blocks)
    return k


def expanded_control():
    faces, bans = octahedron_source()
    square_control(faces, bans)
    k = test_rainbow(faces)
    constraints = {f:0 for f in range(6)}
    unused, _ = geometry(faces)
    for needed in reversed(range(1, k)):
        vs, dual = geometry(faces)
        adj = neighbors(dual, vs)
        for v in sorted(unused):
            for ports_order in permutations((1,5,6)):
                port_map = dict(zip(sorted(adj[v]), ports_order))
                nf, where, change = insert(faces,v,port_map,HEX,0)
                old = [f for f in constraints if v in faces[f]]
                if len(old) > 1 or any(f not in {where[0], where[1]} for f in old):
                    continue
                if trace(nf)[2] != needed:
                    continue
                break
            else:
                continue
            break
        else:
            raise AssertionError('no distinct-site extension on finite model')
        for f in old:
            constraints[f] ^= 1
        for f, target in {3:1,4:0,5:1}.items():
            constraints[where[f]] = target
        bans = [change.get(e,e) for e in bans]
        unused.remove(v)
        faces = nf
    for j in range(len(bans)):
        u,v = bans[j]
        vs, dual = geometry(faces)
        ns = sorted(neighbors(dual,vs)[u] - {v})
        port_map = {**dict(zip(ns,(0,1))), v:7}
        faces, where, change = insert(faces,u,port_map,NEUTRAL,4)
        for f in (1,4,5,6):
            constraints[where[f]] = 1
        bans = [change.get(e,e) for e in bans]
    assert trace(faces)[2] == 1
    assert max(len(faces[f]) for f in constraints) <= 100
    return faces, constraints, k


def count_evidence(faces, pins, outputs=None):
    """Independent finite solver using exact-one domains and face parity propagation."""
    vs, dual = geometry(faces)
    edges = list(dual)
    bits = {e:1<<i for i,e in enumerate(edges)}
    sites = [sum(bits[e] for e in edges if v in e) for v in vs]
    parity = [(sum(bits[e] for e in edges if f in dual[e]), t) for f,t in pins.items()]
    def solve(yes,no):
        while True:
            y0, n0 = yes,no
            for row in sites:
                have = row & yes
                free = row & ~(yes | no)
                if have & (have-1) or not have and not free:
                    return 0
                if have:
                    no |= free
                elif not free & (free-1):
                    yes |= free
            for row,t in parity:
                mismatch = ((row & yes).bit_count() & 1) ^ t
                free = row & ~(yes | no)
                if not free:
                    if mismatch:
                        return 0
                elif not free & (free-1):
                    if mismatch:
                        yes |= free
                    else:
                        no |= free
            if yes & no:
                return 0
            if (yes,no) == (y0,n0):
                break
        remaining = [row & ~(yes | no) for row in sites if not row & yes]
        if not remaining:
            if outputs is not None:
                outputs.append(frozenset(e for e,b in bits.items() if yes & b))
            return 1
        pivot = min(remaining,key=int.bit_count)
        total = 0
        while pivot:
            bit = pivot & -pivot
            pivot ^= bit
            total += solve(yes|bit,no)
        return total
    return solve(0,0)


def seeded_controls(faces, pins):
    assert [w for w in product(range(2), repeat=4)
            if all(sum(w[i] for i in t) == 1 for t in [(0,1,2),(0,1,3),(0,2,3)])] == [(1,0,0,0)]
    for x,y in product(range(2), repeat=2):
        valid = []
        for z,a,b,c,d in product(range(2), repeat=5):
            if x+a+b == 1 and (1-x)+c+d == 1 and y+a+c == 1 and (1-z)+d == 1:
                valid.append((z,a,b,c,d))
        assert len(valid) == 1 and valid[0][0] == x*y and valid[0][1+2*x+y] == 1
    outputs = []
    assert count_evidence(faces,pins,outputs) == 3
    _, dual = geometry(faces)
    signatures = [tuple(sum(f in dual[e] for e in m) % 2 for f in range(len(faces))) for m in outputs]
    assert len(set(signatures)) == 3
    seed = signatures[0]
    counts = [sum(y != seed[f] for y in column) for f,column in enumerate(zip(*signatures))]
    assert sum(counts) >= 2
    additional = dict(pins)
    for f, c in enumerate(counts):
        if c:
            additional[f] = seed[f]
    assert count_evidence(faces,additional) == 1
    print('Supplied matching: three distinct complete face words; compatible additional observations isolate the dummy.')


if __name__ == '__main__':
    chamber(HEX,0,(1,5,6),{3:1,4:0,5:1}, {(1,):[43],(5,):[111],(6,):[175]},
            [((1,1),(5,1)),((1,0),(5,2)),((6,0),(6,2))])
    chamber(NEUTRAL,4,(0,1,7),{1:1,4:1,5:1,6:1}, {(0,):[114],(1,):[114]},
            [((0,0),(1,0)),((0,2),(7,2)),((1,3),(7,3))])
    faces,pins,k = expanded_control()
    seeded_controls(faces,pins)
    print('Square reduction: 3 original assignments, 48 unpruned base matchings.')
    print(f'{k} original strands -> 1; {len(geometry(faces)[0])} physical sites, {len(pins)} pinned faces, three matching completions.')
    print('Both three-poles: complete matching and corner tables verified.')
