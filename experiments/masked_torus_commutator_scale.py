"""Exact Pauli tests under translating a torus with two long segments."""

from collections import Counter
from itertools import combinations, product

from masked_torus_holonomies import IDENTITY, SQUARE, charges, fold, multiply, signed
from masked_clause_cut_laws import Torus


PATHS = ("20 10 13", "20 30 33", "20 21 11",
         "12 13", "12 22 23 33", "12 11",
         "02 03 13", "02 32 33", "02 01 11")


def route(torus):
    k = torus.k
    images = ((0,1,2,3), (0,k-3,k-2,k-1))
    edge_index = {frozenset(e): i for i,e in enumerate(torus.edges)}
    operators = [IDENTITY]*len(edge_index)
    interiors, ends = set(), set()
    for index, path in enumerate(PATHS):
        old = [tuple(map(int, pair)) for pair in path.split()]
        def point(v):
            return tuple(images[n][i] for n,i in enumerate(v))
        complete = [point(old[0])]
        for u,v in zip(old,old[1:]):
            axis = int(u[1] != v[1])
            step = 1 if (v[axis]-u[axis]) % 4 == 1 else -1
            p = point(u)
            while p != point(v):
                q = list(p)
                q[axis] = (q[axis]+step) % k
                p = tuple(q)
                complete.append(p)
        assert not interiors.intersection(complete)
        assert not ends.intersection(complete[1:-1])
        ends.update((complete[0],complete[-1]))
        interiors.update(complete[1:-1])
        for u,v in zip(complete,complete[1:]):
            i = edge_index[frozenset((u,v))]
            assert operators[i] == IDENTITY
            operators[i] = SQUARE[index//3][index%3]
    assert [v for v,q in charges(torus,operators).items() if q] == [point((1,1))]
    core = set(product(*images))
    horizontal, vertical = SQUARE[0][2], SQUARE[2][1]
    for v in torus.vertices-core:
        actual = {operators[i] for i in torus.stars[v]}-{IDENTITY}
        assert not actual or (v[0]==2 and actual=={horizontal}) or (
            v[1]==k-2 and actual=={vertical})
    return operators, edge_index


def verify(k):
    torus = Torus(k)
    ops, edge_index = route(torus)
    bad_offsets = Counter()
    edges_at = {v:{ops[i] for i in torus.stars[v]}-{IDENTITY} for v in torus.vertices}
    active = [v for v,s in edges_at.items() if s]
    for v,w in product(active,repeat=2):
        if any(multiply(a,b)!=multiply(b,a) for a,b in product(edges_at[v],edges_at[w])):
            offset = tuple((w[i]-v[i]) % k for i in range(2))
            bad_offsets[offset] += 1
    max_bad = max(bad_offsets.values())
    assert max_bad <= 34
    for i,j in sorted(torus.vertices):
        h = [ops[edge_index[frozenset((((i+t+1)%k,j),((i+t+1)%k,(j+1)%k)))]]
             for t in range(k)]
        v = [ops[edge_index[frozenset(((i,(j+t+1)%k),((i+1)%k,(j+t+1)%k)))]]
             for t in range(k)]
        pairs = sum(multiply(a,b)!=multiply(b,a) for a,b in product(h,v))
        assert pairs % 2 == 1 and multiply(fold(h),fold(v)) == signed(multiply(fold(v),fold(h)),1)
    return max_bad


if __name__ == '__main__':
    print('Maximum translates with a noncommuting star pair at fixed displacement:',
          [(k, verify(k)) for k in (4,5,7,12,31)])
