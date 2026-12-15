"""Direct exterior multiplication in the quotient in the receiver's order."""
from collections import Counter, defaultdict
from itertools import combinations, product
from operator import xor
from functools import reduce

from recovering_paired_slots_of_an_arbitrary_red_matching import paired, rows
from acquiring_an_order_before_mixed_affine_readouts import bits, multiply, plane, polar
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import restrict


def get(M, y):
    n, F = rows(M, y)
    size = sum(len(X)-2 for X in M)
    d, G, _ = restrict(n, F[:size], F[size:])
    assert len(G) == size
    owner = []
    last = []
    for slot, X in enumerate(M):
        owner.extend([slot//2]*(len(X)-2))
        last.append(len(owner)-4)
    return n, d, G, owner, last


def wedge(A, B):
    W = set()
    for i in A:
        for j in B:
            if not (i & j):
                W.symmetric_difference_update((i | j,))
    return W


def dependencies(cols):
    pivots = {}
    for i, col in enumerate(cols):
        x, w = col.copy(), 1 << i
        while x:
            j = max(x)
            if j not in pivots:
                pivots[j] = x, w
                break
            a, b = pivots[j]
            x ^= a
            w ^= b
        if not x:
            yield w


def factors(f):
    P = plane(polar(f))
    if P is None:
        return False
    a, b = P
    return any(f == multiply(set(bits(a)) | A, set(bits(b)) | B)
               for A, B in product([set(), {0}], repeat=2))


def cuts(E, M, last):
    vertices, colors = defaultdict(list), defaultdict(list)
    for i, (u, v, c) in enumerate(E):
        for h, w in enumerate([u, v]):
            vertices[w].append([last[2*i+h]+1, last[2*i+h]+2])
        colors[c].append([last[2*i], last[2*i+1]])
    for v, G in vertices.items():
        if len(G) == 2:
            yield 'vertex', v, G
    for c, G in colors.items():
        if len(G) == 2 and len(M[2*next(i for i,e in enumerate(E) if e[2]==c)]) > 7:
            yield 'color', c, G


def actual(E, hi, k, echo=True):
    M, dy = paired(4, E, 0, hi)
    n, d, G, owner, last = get(M, dy(k))
    P = list(map(polar,G))
    assert not list(dependencies(P))
    index = list(combinations(range(len(G)), 2))
    cross = sum(1 << h for h,(i,j) in enumerate(index) if owner[i] != owner[j])
    ker = list(dependencies(wedge(P[i],P[j]) for i,j in index))
    marks = {}
    for name, v, (A,B) in cuts(E, M, last):
        z = sum(1 << index.index(tuple(sorted((a,b)))) for a,b in product(A,B))
        a = reduce(xor, (G[i] for i in A))
        b = reduce(xor, (G[i] for i in B))
        assert not wedge(polar(a),polar(b)) and plane(polar(a^b))
        marks[name,v] = z, tuple(map(factors,(a,b,a^b)))
    S = [set(bits(z)) for z,_ in marks.values()]
    assert not list(dependencies(S))
    T = [set(bits(w & cross)) for w in ker]
    assert len(list(dependencies(T))) == len(T)-len(S)
    assert len(list(dependencies(T+S))) == len(T)
    data = n,d,len(G),len(ker),len(S),{i:b for i,(z,b) in marks.items()}
    if echo:
        print(hi,k,data)
    return data


def examples():
    X = [(a,b,int((a,b) in [(0,1),(2,3)])) for a,b in combinations(range(4),2) if (a,b)!=(1,3)]
    Y = [(a,b,int(b<3)) for a,b in combinations(range(4),2)]
    for E, hi in [(X,1),(X,2),(Y,2)]:
        for k in range(hi+1):
            actual(E,hi,k)


if __name__ == '__main__':
    examples()
