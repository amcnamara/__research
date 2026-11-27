"""Check compression of mixtures of even and odd facial square observations."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

from affine_formula_routes import physical_mesh
from selecting_nonseparating_matchings import edge, matchings, neighbors


def board():
    exterior, square_edges = physical_mesh(list(combinations(range(4),3)))
    flags = sorted({v for p in exterior for v in p})
    vid = {v:i for i,v in enumerate(flags)}
    def ids(p):
        return edge(*(vid[v] for v in p))
    edges = {ids(p) for p in exterior}
    squares = []
    for a,b in square_edges.values():
        rim = [ids(a[0]),ids(b[1]),ids(a[1]),ids(b[0])]
        assert all(set(rim[i]) & set(rim[(i+1)%4]) for i in range(4))
        squares.append(rim)
        edges.update(rim)
    return set(vid.values()),edges,squares


def count_compressed(sites, edges, squares, evidence):
    hidden, covered = set(), set()
    for rim,b in zip(squares,evidence):
        if b is not None:
            hidden.update(rim)
            covered.update(v for e in rim for v in e)
    links = edges - hidden
    at = defaultdict(list)
    for e in links:
        for v in e:
            at[v].append(e)
    relations = defaultdict(list)
    even = []
    for rim,b in zip(squares,evidence):
        if b is None:
            continue
        ports = [at[next(iter(set(rim[i-1]) & set(rim[i])))][0] for i in range(4)]
        if b:
            equations = [(ports[0],ports[2],1),(ports[1],ports[3],1)]
        else:
            equations = [(ports[0],e,0) for e in ports[1:]]
            even.append(ports[0])
        for u,v,p in equations:
            relations[u].append((v,p))
            relations[v].append((u,p))
    phase, offset, size = {}, {}, 0
    for e in links:
        if e in phase:
            continue
        phase[e],offset[e] = size,0
        size += 1
        todo = [e]
        while todo:
            u = todo.pop()
            for v,p in relations[u]:
                value = offset[u]^p
                if v in phase:
                    if offset[v] != value:
                        return 0,-1
                else:
                    phase[v],offset[v] = phase[u],value
                    todo.append(v)
    weights = [[1,1] for bit in range(size)]
    for e in even:
        weights[phase[e]][offset[e]] *= 2
    outside = sites-covered
    sockets = [[] for bit in range(size)]
    for v in outside:
        for e in at[v]:
            sockets[phase[e]].append((v,offset[e]))
    assert all(len(row)%2==0 for row in sockets)
    large = [i for i,row in enumerate(sockets) if len(row)>2]
    total = 0
    for values in product(range(2),repeat=len(large)):
        occupied = []
        factor = Fraction(1)
        for i,x in zip(large,values):
            factor *= weights[i][x]
            occupied.extend(v for v,s in sockets[i] if x^s)
        if len(set(occupied)) != len(occupied):
            continue
        remaining = outside-set(occupied)
        weighted = defaultdict(list)
        def add(u,v,w):
            if u != v and u in remaining and v in remaining:
                weighted[u].append((v,w))
                weighted[v].append((u,w))
        for i,row in enumerate(sockets):
            if i in large:
                continue
            if not row:
                factor *= sum(weights[i])
                continue
            (u,s),(v,t) = row
            if s==t:
                factor *= weights[i][s]
                add(u,v,Fraction(weights[i][1-s],weights[i][s]))
            else:
                middle = -i-1
                remaining.add(middle)
                add(middle,u,weights[i][1-s])
                add(middle,v,weights[i][1-t])
        @lru_cache(None)
        def dimer(rest):
            if not rest:
                return 1
            u = min(rest)
            return sum(w*dimer(rest-{u,v}) for v,w in weighted[u] if v in rest)
        total += factor*dimer(frozenset(remaining))
    assert total == int(total)
    return int(total),len(large)


if __name__ == '__main__':
    sites,edges,squares = board()
    hist = Counter(tuple(len(set(rim) & m)%2 for rim in squares)
                   for m in matchings(neighbors(edges,sites),sites))
    summary = Counter()
    for evidence in product((None,0,1),repeat=len(squares)):
        expected = sum(n for word,n in hist.items() if all(e is None or e==b for e,b in zip(evidence,word)))
        actual,large = count_compressed(sites,edges,squares,evidence)
        assert actual == expected
        summary[large] += 1
    print('matching count and mixed evidence cases by number of large components:',sum(hist.values()),dict(summary))
