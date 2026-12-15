"""Recover edge blocks after affine elimination when two supports can cross."""
from itertools import combinations
from random import Random

from recovering_guarded_hole_menus_after_all_parities import (
    add, apply, basis, bits, indexbits, plane, polar, solver, thin, units)
from splitting_the_exterior_kernel_of_paired_slots import reduced
from closed_public_products_below_the_last_degree import insert, nullspace


def moments(P, X):
    """Use symmetric matrices including diagonals, not just alternating rows."""
    m = len(P)
    C = {}
    adj = {}
    for j, p in enumerate(P):
        for v in p:
            a, b = indexbits(v)
            adj[a, b] = adj.get((a, b), 0) | (1 << j)
    for i, j in combinations(range(len(X)), 2):
        x, y = X[i], X[j]
        c = 0
        for (a,b), v in adj.items():
            if ((x >> a & y >> b) ^ (x >> b & y >> a)) & 1:
                c ^= v
        C[i,j] = c

    def product(x,y):
        z = x & y
        for a in indexbits(x):
            z ^= (y & ((1<<a)-1)) << shifts[a]
        for a in indexbits(y):
            z ^= (x & ((1<<a)-1)) << shifts[a]
        return z

    def tests():
        for i, j, k, l in combinations(range(len(X)), 4):
            yield (product(C[i,j], C[k,l]) ^ product(C[i,k], C[j,l]) ^
                   product(C[i,l], C[j,k]))

    shifts = [m+a*(a-1)//2 for a in range(m)]
    lower = [(a,b) for a in range(m) for b in range(a)]
    if len(X) <= 40:
        packed = reduced(tests(),m+len(lower))
    else:
        # Avoid storing all four-subsets on the full fallback.
        piv = {}
        for row in tests():
            insert(piv,row)
        packed = nullspace(piv,m+len(lower))[1]
    A, D = [], []
    for p in packed:
        d = p & ((1<<m)-1)
        H = [d & u for u in units(m)]
        for t in indexbits(p >> m):
            i,j = lower[t]
            H[i] |= 1<<j
            H[j] |= 1<<i
        A.append(H)
        D.append(d)
    return A, D


def separate(P, probes, A, D, log):
    """For each syndrome retain the matrices M with Mh = bit * diag(M)."""
    found = set()
    cells = [units(len(A))]
    widths = []
    for h in probes:
        L = [apply(B,h) for B in A]
        R = [x^y for x,y in zip(L,D)]
        new = []
        for cols in cells:
            for test in (L,R):
                K = solver([apply(test,z) for z in cols])[1]
                if len(K) > 1:
                    new.append([apply(cols,z) for z in K])
                elif K:
                    c = apply(cols,K[0])
                    s = apply(D,c)
                    if s and plane(add(P,s)):
                        found.add(s)
        widths.append(len(new))
        if not new:
            log.append(("cells",len(A),widths,len(found)))
            return found
        cells = new
    log.append(("open",len(A),widths))


def pieces(S, log):
    """Maximal stars on simple selectors. Delete only the two inter-edge types."""
    near = {x:{v for v in S if x == v or x^v in S} for x in S}
    maximal = sorted({frozenset(N & near[y]) for x,N in near.items()
                      for y in N if x < y}, key=sorted)
    if any(len(A) not in (3,15) or any(x^y not in A for x,y in combinations(A,2))
           for A in maximal):
        return
    centres = {i for i,A in enumerate(maximal) if len(A)==15}
    graph = {i:set() for i in range(len(maximal))}
    for i,j in combinations(graph,2):
        if maximal[i] & maximal[j]:
            graph[i].add(j)
            graph[j].add(i)
    bridges = {i for i,N in graph.items() if len(N & centres) == 2}
    endpoints = {i for i,N in graph.items() if i not in centres and
                 not (N & centres) and len(N)==2 and
                 all(graph[j] & centres for j in N) and
                 len(set().union(*(graph[j] & centres for j in N))) == 2}
    unseen = set(graph) - bridges - endpoints
    out = []
    while unseen:
        ids = [min(unseen)]
        unseen.remove(ids[0])
        for i in ids:
            for j in sorted(graph[i] & unseen):
                unseen.remove(j)
                ids.append(j)
        if len(set(ids)&centres) != 1:
            return
        out.append(basis(sorted(set().union(*(maximal[j] for j in ids)))))
    log.append(("stars",len(centres),len(bridges),len(endpoints),sorted(map(len,out))))
    return out


def irreducible(k):
    """Deterministic fallback only. Trial monic factors through half degree."""
    def divides(f,g):
        while f.bit_length() >= g.bit_length():
            f ^= g << (f.bit_length()-g.bit_length())
        return not f
    for f in range((1<<k)+1,2<<k,2):
        if all(not divides(f,g) for g in range(3,2<<(k//2),2)):
            return f
    raise ValueError("no irreducible")


def evaluations(m, k=None):
    """Project by evaluating coefficient words as polynomials over GF(2^k)."""
    if k is None:
        k = 14 + (m*m*m).bit_length()
    f = irreducible(k)
    for t in range(1<<k):
        H = [0]*k
        x = 1
        for i in range(m):
            for j in indexbits(x):
                H[j] |= 1<<i
            a, b = 0, x
            for j in range(k):
                if t >> j & 1:
                    a ^= b
                b <<= 1
                if b >> k:
                    b ^= f
            x = a
        yield H


def grouping(n,F,log,*,seed=239,full=False):
    """Enumerate simple selectors. Use full=True for the complete fallback."""
    P = list(map(polar,F))
    m = len(P)
    if m < 2 or len(thin(n,P)) != m:
        return
    rng = Random(seed)
    t = 4
    while t*(t-1)*(t-2)*(t-3) < 12*m*(m+1):
        t += 1
    X = units(n) if t >= n or full else [rng.getrandbits(n) for _ in range(t)]
    A,D = moments(P,X)
    log.append(("moments",n,m,len(X),len(A)))
    S = separate(P, [rng.getrandbits(m) for _ in range(3*m.bit_length()+12)], A,D,log)
    if S is None and full:
        for H in evaluations(m):
            S = separate(P,H,A,D,log)
            if S is not None:
                break
    if not S:
        return
    C = pieces(S,log)
    if not C or sum(map(len,C))!=m or len(basis(sum(C,[])))!=m:
        return
    out = []
    for B in C:
        support = []
        for z in B:
            T = [0]*n
            for t in add(P,z):
                i,j = indexbits(t)
                T[i] |= 1<<j
                T[j] |= 1<<i
            support.extend(T)
        out.append((basis(support),B))
    return out
