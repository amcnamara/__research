"""Integer adjacency filter on permuted finite regular signed-rail fixtures."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


def fixture(clauses, strength, seed, copies):
    rng = Random(seed)
    owners = {}
    for c, row in enumerate(clauses):
        for j, lit in enumerate(row):
            owners[c,j] = abs(lit)-1
    count = [list(owners.values()).count(i) for i in sorted(set(owners.values()))]
    assert len(set(count)) == 1
    k = (strength*copies)//count[0]
    assert k*count[0] == strength*copies
    vertices = [(c,j,rail,h) for c,j in owners for rail in (-1,1) for h in range(k)]
    rng.shuffle(vertices)
    by_id = {v:i for i,v in enumerate(vertices)}
    edges = set()
    def insert(a, b):
        pair = tuple(sorted((by_id[a], by_id[b])))
        assert pair[0] != pair[1] and pair not in edges
        edges.add(pair)
    for first in vertices:
        if first[2] == 1:
            for second in vertices:
                if second[2] == -1 and owners[first[:2]] == owners[second[:2]]:
                    insert(first, second)
    for c, row in enumerate(clauses):
        for j,l in combinations(range(3), 2):
            for flip in (-1,1):
                match = list(range(k))
                rng.shuffle(match)
                for h in range(k):
                    for offset in range(copies):
                        target = match[(h+offset)%k]
                        insert((c,j,flip*(1 if row[j]>0 else -1),h),
                               (c,l,flip*(1 if row[l]>0 else -1),target))
    adj = [set() for _ in vertices]
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(nbrs) == (strength+2)*copies for nbrs in adj)
    return adj, [(owners[c,j],r) for c,j,r,_ in vertices], edges


def filtered_row(adj, source, length):
    # The numerator below is (2d)^L times row_source Q_L.
    degree = len(adj[0])
    first = (7*length+7)//8
    coeffs = {t:(-1)**(t-first)*comb(length,t)*comb(t-1,first-1)*(2*degree)**(length-t)
              for t in range(first,length+1)}
    row = [int(i == source) for i in range(len(adj))]
    result = [0]*len(adj)
    for t in range(1,length+1):
        row = [degree*row[v]-sum(row[u] for u in nbrs) for v,nbrs in enumerate(adj)]
        if t >= first:
            c = coeffs[t]
            result = [x+c*y for x,y in zip(result,row)]
    return result


def control(clauses, seed, strength=12, copies=1):
    adj, planted, edges = fixture(clauses, strength, seed, copies)
    n = len(adj)
    decoder = {}
    groups = []
    for v in range(n):
        row = filtered_row(adj, v, 48)
        fiber = [w for w in range(n) if 2*abs(row[w]) > row[v]]
        assert set(fiber) == {w for w in range(n) if planted[w][0] == planted[v][0]}
        for w in fiber:
            assert (row[w]>0) == (planted[w][1]==planted[v][1])
        if v not in decoder:
            groups.append(planted[v])
            for w in fiber:
                decoder[w] = len(groups)-1, 1 if row[w]>0 else -1
    checked = 0
    for signs in product((-1,1),repeat=len(groups)):
        word = [signs[decoder[v][0]]*decoder[v][1] for v in range(n)]
        cut = sum(word[u]!=word[v] for u,v in edges)
        native = {i:sign*rail for (i,rail),sign in zip(groups,signs)}
        loss = 0
        for row in clauses:
            values = [native[abs(lit)-1]*(1 if lit>0 else -1) for lit in row]
            loss += len(set(values)) == 1
        m = len(clauses)
        assert 4*loss*len(edges) == m*((3*strength+4)*len(edges)-3*(strength+2)*cut)
        checked += 1
    if copies >= 2:
        def key(row):
            signs = tuple(sorted(row))
            return min(signs, tuple((i,-s) for i,s in signs))
        unseen = set(range(n))
        components = Counter()
        while unseen:
            start = unseen.pop()
            stack = [start]
            by_site = {}
            while stack:
                v = stack.pop()
                i,s = decoder[v]
                assert by_site.setdefault(i,s) == s
                new = {u for u in adj[v] if decoder[u][0] != i and u in unseen}
                unseen.difference_update(new)
                stack.extend(new)
            assert len(by_site) == 3
            components[key(by_site.items())] += 1
        base_id = {old:(i,r) for i,(old,r) in enumerate(groups)}
        expected = Counter()
        for row in clauses:
            signed = []
            for lit in row:
                owner, root_sign = base_id[abs(lit)-1]
                signed.append((owner,root_sign*(1 if lit>0 else -1)))
            expected[key(signed)] += 2
        assert components == expected
    return n*n,checked


if __name__ == "__main__":
    cases = [
        ([(1,-2,3),(-1,-2,3)],39),
        ([(1,-2,3),(-1,2,4),(1,3,-4),(2,-3,4)],82),
        ([tuple((j+k)%7+1 for k in (0,1,3)) for j in range(7)],37),
    ]
    results = [control(rows,seed) for rows,seed in cases]
    results.append(control([(1,-2,3),(-1,2,4),(1,3,-4),(2,-3,4)], 15, strength=6, copies=2))
    print(f"{sum(r[0] for r in results)} exact filter entries on four relabelled regular graphs")
    print("four signed triples recovered by splitting eight connected components")
    print(f"{sum(r[1] for r in results)} gauge-aligned native energy identities, including Fano")
