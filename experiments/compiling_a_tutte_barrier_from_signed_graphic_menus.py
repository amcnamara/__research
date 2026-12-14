"""Emit formal degree-three binary proofs at the graphic matching exit.

The only data argument is the signed clause file.  The proof verifier is
replay_a_printed_cubic_extension_trace.verify, independent of this module.
"""
from functools import reduce
from itertools import combinations
from operator import xor

from cographic_local_normals import maximum_matching
from compiling_a_hall_refutation_from_public_signed_choices import (
    Logged, acquire, add, choices, data, finest, indicators, parity, pins,
    polar, reject, right_inverse, solver, thin, units, values)
from matching_nonrooted_menus_by_their_graphic_differences import moving, origin, realize


def barrier(tables, demand):
    """Compute the Edmonds-Gallai set A.  All its vertices are menus."""
    n = len(tables)
    required = [{1 << j} for j in range(demand.bit_length()) if demand >> j & 1]
    sites = [set(t) for t in tables] + required
    V = set(range(len(sites)))
    graph = [{j for j in V if i != j and t & sites[j]}
             for i,t in enumerate(sites)]

    def cardinality(drop):
        vertices = sorted(V - {drop})
        mates = maximum_matching([[j for j,v in enumerate(vertices) if v in graph[u]]
                                  for u in vertices])
        return sum(x >= 0 for x in mates) // 2

    r = cardinality(None)
    if 2*r == len(V):
        return
    D = {i for i in V if cardinality(i) == r}
    A = set().union(*(graph[i] for i in D)) - D
    assert A <= set(range(n))
    unseen = V - A
    odd = []
    while unseen:
        c = {min(unseen)}
        queue = list(c)
        for i in queue:
            fresh = (graph[i] & unseen) - c
            c.update(fresh)
            queue.extend(sorted(fresh))
        unseen -= c
        if len(c) % 2:
            odd.append(c)
    assert set().union(*odd) == D
    assert len(odd) - len(A) == len(V) - 2*r > 0
    # A label on the surviving side occurs in just one component.
    offers = [set().union(*(sites[j] for j in c)) for c in odd]
    assert sum(map(len,offers)) == len(set().union(*offers))
    return sorted(A), odd, offers


def residual(menus, y, force):
    """Keep a forward map from every pre-quotient syndrome to its last label."""
    forward = [{s:s for s in X} for X in menus]
    M = [set(X) for X in menus]
    periods = []
    while (item := moving(M)) is not None:
        i,p = item
        periods.append((i,p))
        y = min(y,y^p)
        forward = [{s:min(x,x^p) for s,x in t.items()} for t in forward]
        M = [set(t.values()) for t in forward]
    indices = [i for i,X in enumerate(M) if len(X)>1]
    if not indices:
        return
    r = realize({a^b for i in indices for a,b in combinations(M[i],2)},force)
    if r is None:
        return
    image, inc = r
    tables = [origin(M[i],inc) for i in indices]
    if None in tables:
        return
    goal = image(reduce(xor,(min(X) for X in M),y))
    if goal is None:
        return
    demand = goal
    for i,T in zip(indices,tables):
        vertex = {v:k for k,v in T.items()}
        demand ^= vertex[min(M[i])]
        forward[i] = {s:vertex[t] for s,t in forward[i].items()}
    cut = barrier(tables,demand)
    if cut is None:
        return
    A, odd, offers = cut
    # Each vertex in A has an original place index, even after period removal.
    seats = [indices[j] for j in A]
    stats = dict(periods=len(periods),active=len(indices),goal=goal,demand=demand,
                 odd=tuple(map(len,odd)),barrier=tuple(seats),difference_edges=len(inc))
    return forward, seats, offers, stats


def view_from_clauses(n,F,force):
    table = choices(n,F)
    if table is None:
        return
    menus,y,back = table
    if back is None:
        return
    result = residual(menus,y,force)
    if result is None:
        return
    forward,N,offers,stats = result
    # Reconstruct the support bases and affine slopes in the parser's own order.
    G,word,_ = data(n,F)
    parts = finest(n,thin(n,[polar(f) for f in G]))
    U = [a for group in parts for a in group]
    rels = solver([word(polar(f)) for f in G])[1]
    A = [add(G,q) for q in rels]
    H = [add(A,z>>len(U)) for z in solver(U+[sum(f) for f in A])[1]]
    assert y == values(H,0)
    lift = right_inverse(n,U)
    cols = [values(H,lift(1<<i))^y for i in range(len(U))]
    # Append one tag per place. These are constant terms, not proof variables.
    tags = [1<<(len(H)+i) for i in range(len(menus))]
    points = [(i,s) for i,M in enumerate(menus) for s in sorted(M)]
    inputs = [s|tags[i] for i,s in points] + [y|sum(tags)]
    transpose = solver([sum(parity(e,s)<<j for j,s in enumerate(inputs))
                        for e in units(len(H)+len(tags))])[0]
    sets = [set() for _ in menus]
    Q = list(range(len(N)+1))
    directions = []
    for a in Q:
        rhs = 1<<len(points)
        for j,(i,s) in enumerate(points):
            if i in N and forward[i][s] in offers[a]:
                rhs |= 1<<j
                sets[i].add(a)
        d = transpose(rhs)
        assert d is not None
        assert all(parity(d,p)==(rhs>>j & 1) for j,p in enumerate(inputs))
        directions.append(d)
    return (parts,lift,cols,tags,directions,N,len(stats["odd"]),sets,Q),stats


def compile_tutte(rows, *, force=False):
    """Decline all exits except a barrier after the graphic span test."""
    rows = tuple(map(tuple,rows))
    if not rows or any(len(r)!=3 or len(set(map(abs,r)))!=3 or 0 in r for r in rows):
        return
    index = {x:i+1 for i,x in enumerate(sorted({abs(v) for r in rows for v in r}))}
    rows = tuple(tuple(index[abs(v)] if v>0 else -index[-v] for v in r) for r in rows)
    parsed = acquire(rows)
    if parsed is None or not pins(rows):
        return
    n,F,_,_,_ = parsed
    found = view_from_clauses(n,F,force)
    if found is None:
        return
    view,stats = found
    proof = Logged(rows)
    X,local = indicators(proof,rows,n,F,view)
    k = len(view[5])
    if k:
        reject(proof,X,k)
    stats.update(local)
    stats.update(places=len(view[0]),cut=(k+1,k),depth=max(proof.depth.values()),
                 gates=dict(proof.kind),definitions=len(proof.new_rows))
    return proof.certificate(rows),stats
