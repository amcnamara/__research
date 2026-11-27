"""Exact linear-scope readouts, comparison discovery and native expander wiring."""

from collections import defaultdict, deque
from itertools import combinations, product
from random import Random

from conditional_implication_moments import gadget


def indices(rows):
    lookup, centers = {},defaultdict(list)
    for j, row in enumerate(rows):
        assert len(set(row)) == 3
        for a,b in combinations(sorted(row),2):
            assert (a,b) not in lookup
            lookup[a,b] = j
        for i in row:
            centers[i].append((j,tuple(t for t in row if t != i)))
    return lookup,centers


def comparisons(rows):
    lookup,centers = indices(rows)
    def owner(a,b):
        return lookup.get((a,b) if a < b else (b,a))
    result = {}
    for co in centers.values():
        for (i,(a,b)),(j,(c,d)) in combinations(co,2):
            for x,y in ((c,d),(d,c)):
                left,right = owner(a,x),owner(b,y)
                if left is None or right is None:
                    continue
                first = next(t for t in rows[left] if t not in (a,x))
                last = next(t for t in rows[right] if t not in (b,y))
                if first == last:
                    continue
                key = tuple(sorted((i,j,left,right)))
                assert key not in result
                result[key] = tuple(sorted((first,last)))
    return result


def small_comparisons():
    rng = Random(868)
    checked = 0
    for _ in range(22):
        rows = [(0,2,3),(1,4,5),(2,4,6),(3,5,6)]
        pairs = {p for row in rows for p in combinations(sorted(row),2)}
        for _ in range(80):
            row = tuple(sorted(rng.sample(range(20),3)))
            pp = set(combinations(row,2))
            if not pairs & pp:
                pairs.update(pp)
                rows.append(row)
            if len(rows) == 18:
                break
        masks = [sum(1 << i for i in row) for row in rows]
        exhaustive = {}
        for a,b,c,d in combinations(range(len(rows)),4):
            x = masks[a]^masks[b]^masks[c]^masks[d]
            if x.bit_count() == 2:
                exhaustive[a,b,c,d] = tuple(i for i in range(20) if x >> i & 1)
            checked += 1
        assert comparisons(rows) == exhaustive
    return checked


def seed(n):
    planted = [Random(923+i).randrange(2) for i in range(n)]
    planted[:3] = [0,0,0]
    rows, forbidden = [],[]
    private = [6+4*i for i in range(28)]
    names = dict(enumerate([0,1,2]+private, start=1))
    for j,f in enumerate(list(product(range(2),repeat=3))[1:]):
        guards = tuple((-1 if value else 1)*(i+1) for i,value in enumerate(f))
        first = 4+4*j
        local = gadget(guards, first, 1)
        def valid(public, aux):
            values = dict(enumerate(public,start=1)) | dict(enumerate(aux,start=first))
            return all(any(values[abs(lit)] != (lit < 0) for lit in r) for r in local)
        for public in product(range(2),repeat=3):
            assert any(valid(public,bits) for bits in product(range(2),repeat=4)) == (public != f)
        fill = next(bits for bits in product(range(2),repeat=4) if valid((0,0,0),bits))
        for k,value in enumerate(fill):
            planted[names[first+k]] = value
        for r in local:
            rows.append(tuple(names[abs(lit)] for lit in r))
            forbidden.append(tuple(int(lit < 0) for lit in r))
    for i in range(3,n):
        r = (i,i-1,i-3)
        rows.append(r)
        forbidden.append((1-planted[i],planted[i-1],planted[i-3]))
    indices(rows)
    return planted,rows,forbidden


def test_expander(side):
    n = side*side
    planted,rows,forbidden = seed(n)
    edges = []
    for x,y in product(range(side),repeat=2):
        u = side*x+y
        for a,b in ((x+2*y,y),(x+2*y+1,y),(x,y+2*x),(x,y+2*x+1)):
            v = (a % side)*side+(b % side)
            if u != v:
                edges.append((u,v))
    co_used = [set() for _ in range(n)]
    def add_pairs(row):
        for u,v in combinations(row,2):
            assert u != v and v not in co_used[u]
            co_used[u].add(v)
            co_used[v].add(u)
    for row in rows:
        add_pairs(row)
    load = [0]*n
    intended = {}
    cursor = 0
    for edge_id,(u,v) in enumerate(edges):
        excluded = co_used[u] | co_used[v] | {u,v}
        inside = []
        while len(inside) < 5:
            for _ in range(n):
                cursor = (cursor+1) % n
                if cursor not in excluded and load[cursor] < 40:
                    break
            else:
                raise AssertionError('bounded-degree placement exhausted on this control')
            inside.append(cursor)
            load[cursor] += 1
            excluded.update(co_used[cursor])
            excluded.add(cursor)
        a,b,c,h,z = inside
        start = len(rows)
        for j,row in enumerate(((u,a,b),(v,c,h),(a,c,z),(b,h,z))):
            add_pairs(row)
            rows.append(row)
            wrong_parity = edge_id % 113 == 0 and j == 0
            x,y,s = (planted[k] for k in row)
            forbidden.append((1-x,y ^ int(wrong_parity),s))
        intended[tuple(range(start,start+4))] = tuple(sorted((u,v)))
    found = comparisons(rows)
    assert all(found.get(key) == val for key,val in intended.items())
    assert {i for val in intended.values() for i in val} == set(range(n))
    assert all(tuple(planted[i] for i in row) != f for row,f in zip(rows,forbidden))
    preferred = [1 ^ (sum(f)%2) for f in forbidden]
    signed = defaultdict(list)
    bad = 0
    for steps,(u,v) in intended.items():
        parity = sum(preferred[j] for j in steps)%2
        signed[u].append((v,parity))
        signed[v].append((u,parity))
        bad += parity != (planted[u]^planted[v])
    assert 0 < bad == (len(intended)+112)//113
    # Exercise the actual signed edges. BFS provides an initialization for majority sweeps.
    values = {0:planted[0]}
    queue = deque(values)
    while queue:
        u = queue.popleft()
        for v,p in signed[u]:
            if v not in values:
                values[v] = values[u]^p
                queue.append(v)
    assert len(values) == n
    for _ in range(20):
        for i in range(n):
            ones = sum(values[j]^p for j,p in signed[i])
            if 2*ones != len(signed[i]):
                values[i] = int(2*ones > len(signed[i]))
    loss = min(sum(tuple(values[i]^orient for i in row) == f
                   for row,f in zip(rows,forbidden)) for orient in (0,1))
    return n,len(rows),len(found),len(intended),bad,loss


def singletons(n):
    # Labels are output, AD, AE, BC, BD, BE, CD, CE.
    base = [(0,1,2),(3,4,5),(3,6,7),(1,4,6),(2,5,7)]
    offs = [(1 << i)-1 for i in range(8)]
    planted = [int((i*13+5).bit_count() % 2) for i in range(n)]
    rows,forbidden,decoded = [],[],[]
    for s in range(n):
        mask = parity = 0
        for j,sites in enumerate(base):
            row = tuple((s+offs[i])%n for i in sites)
            mask ^= sum(1 << i for i in row)
            x,y,z = (planted[t] for t in row)
            f = (1-x,y ^ int(s%17 == 0 and j == 2),z)
            rows.append(row)
            forbidden.append(f)
            parity ^= 1 ^ (sum(f)%2)
        assert mask == (1 << s)
        decoded.append(parity)
    _,centers = indices(rows)
    assert {len(c) for c in centers.values()} == {15}
    B = (n+16)//17
    assert sum(x != y for x,y in zip(decoded,planted)) == B
    loss = sum(tuple(decoded[t] for t in row) == f for row,f in zip(rows,forbidden))
    assert loss <= 15*B
    return n,loss,B


if __name__ == '__main__':
    print('Exhaustive four-row XOR comparisons:',small_comparisons())
    print('Physical sites, raw rows, intrinsic comparisons, planted edges, bad edges, raw loss:',
          *test_expander(23))
    print('Absolute-readout sites, measured raw loss, parity errors:', *singletons(257))
