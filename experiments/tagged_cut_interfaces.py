"""Finite verifier for tagged cut representatives and bipartite tournament minors."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from random import Random

from tagged_terminal_parity import choices, col, embedding, rank, restrict, tagged
from transversal_parity_cycles import minor


def span(vectors):
    result = frozenset([0])
    for v in vectors:
        if v not in result:
            result |= frozenset(w ^ v for w in result)
    return result


def planes(space, dimension):
    current = {frozenset([0])}
    for _ in range(dimension):
        current = {U | frozenset(x ^ v for x in U)
                   for U in current for v in space-U}
    return list(current)


def words(p0, p1, sites):
    return [(s, span(choices([p0[i] for i in sites], [p1[i] for i in sites], s)))
            for s in range(1 << len(sites))]


def interface(p0,p1,marked):
    m = len(p0)
    R = [i for i in range(m) if marked >> i & 1]
    Z = [i for i in range(m) if not marked >> i & 1]
    F = span([v for i in R for v in (p0[i],p1[i])])
    E = span([v for i in Z for v in (p0[i],p1[i])])
    p = len(E).bit_length()-1-len(Z)
    q = len(F).bit_length()-1-len(R)
    W = E & F
    assert len(W) == 1 << (p+q)
    boundaries = planes(W,p)
    assert len(boundaries) <= 4*(1 << (p*q))
    marked_words = [(s,U) for s,U in words(p0,p1,R) if len(U) == 1 << len(R)]
    unmarked_words = [(s,U) for s,U in words(p0,p1,Z) if len(U) == 1 << len(Z)]
    selected = {}
    for V in boundaries:
        witness = next(((s,U) for s,U in unmarked_words if len(U & V) == 1),None)
        if witness is not None:
            selected[witness[0]] = witness[1]
    kept = {}
    vectors = []
    for s,U in selected.items():
        signature = sum((len(U & V) == 1) << i for i,V in enumerate(boundaries))
        if rank(vectors+[signature]) > len(vectors):
            vectors.append(signature)
            kept[s] = U
    assert len(kept) <= comb(p+q,q)
    def projection(unmarked):
        return {s for s,F1 in marked_words if any(len(F1 & E1) == 1 for _,E1 in unmarked)}
    ground = projection(unmarked_words)
    assert ground == projection(selected.items()) == projection(kept.items())
    return len(boundaries),len(selected),len(kept),len(ground)


def cut_checks():
    rng = Random(57)
    cases = trials = representatives = compressed = words_checked = 0
    for n in range(3,7):
        for _ in range(24):
            A = [0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(2):
                    A[i] |= 1 << j
                    A[j] |= 1 << i
            while True:
                f,g,h = [rng.randrange(1, 1 << n) for _ in range(3)]
                if rank((f,g,h)) == 3:
                    break
            p0,p1 = tagged(A,f,g,h)
            if not any(rank(choices(p0,p1,s))==n+1 for s in range(1 << (n+1))):
                continue
            for _ in range(4):
                marked = (1 << n) | rng.randrange(1 << n)
                b,r,c,w = interface(p0,p1,marked)
                cases += 1
                trials += b
                representatives += r
                compressed += c
                words_checked += w
    return cases,trials,representatives,compressed,words_checked


def orbit3(C):
    masks = []
    for perm in permutations(range(3)):
        for flip in (0,7):
            masks.append(tuple(sorted(flip ^ sum((r >> i & 1) << j for j,i in enumerate(perm))
                                      for r in C)))
    return min(masks)


def row_supports(C,m):
    n = len(C)
    complement = [r ^ ((1 << m)-1) for r in C]
    by_size = [[] for _ in range(m+1)]
    for D in range(1 << m):
        by_size[D.bit_count()].append(D)
    return [I for I in range(1 << n) if I.bit_count() <= m and
            any(minor(C,I,D) and minor(complement,I,D) for D in by_size[I.bit_count()])]


def bipartite_checks():
    patterns = [c for c in product(range(8),repeat=3) if rank(c) == rank([r^7 for r in c]) == 3]
    assert len(patterns) == 72 and {orbit3(c) for c in patterns} == {(1,2,5)}
    rng = Random(622)
    outcomes = Counter()
    for n,m,trials in ((4,6,65),(5,5,90),(6,7,90),(8,7,55)):
        for _ in range(trials):
            C = [rng.randrange(1 << m) for _ in range(n)]
            if rng.randrange(3) == 0:
                C[1] = C[0]
            supported = row_supports(C,m)
            assert any(I.bit_count()%2 for I in supported) == any(I.bit_count()==3 for I in supported)
            for R in (rng.randrange(1 << n), (1 << n)-1):
                active = {i for i in range(n) if any(w >> i & 1 for w in supported)}
                duplicates = [(i,j) for i,j in combinations(active,2) if C[i] == C[j]
                              and (R >> i ^ R >> j) & 1]
                odd = [s for s in supported if (s&R).bit_count()%2]
                if duplicates:
                    i,j = duplicates[0]
                    s = next(s for s in supported if s >> i & 1)
                    assert s ^ (1 << i) ^ (1 << j) in supported
                    assert odd
                    outcomes['twins'] += 1
                elif odd:
                    assert min((s&R).bit_count() for s in odd) <= 3
                    outcomes['small'] += 1
                else:
                    outcomes['constant'] += 1
    for m in range(3,6):
        full = (1 << m)-1
        B = [(1 << i) << m for i in range(m)] + [full ^ (1 << i) for i in range(m)]
        source,M,feasible = embedding(B,(full,full << m),0)
        R = full | (3 << (2*m))
        assert all(not (s&R).bit_count()%2 for s in feasible)
        assert len(feasible) == 1 << m
        assert rank([r >> m & full for r in B[:m]]) == m
        assert rank(B[m:]) >= m-1
    return len(patterns),dict(sorted(outcomes.items()))


if __name__ == '__main__':
    print('splits, boundary planes, representatives, retained independent representatives, projections')
    print(cut_checks())
    print('forbidden patterns and one-sided bipartite parity tests',bipartite_checks())
