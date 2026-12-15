"""Public ternary probes after a simultaneous choice away from triangles.

Only external arc requests. No drawing of the ring or list of intact pieces.
A failed choice outside the proved promise is not a refutation of the pin.
"""
from collections import defaultdict

import numpy as np

from choosing_a_square_line_by_successive_ternary_probes import (
    Trial, close, f, reduce_affine, requested_index,
)


def prepare(C, key, extra=()):
    """Keys are literals requesting selection of an option on a link."""
    A = Trial(C,key)
    A.extra = tuple(extra)
    if not A.extra:
        return A
    A.U = A.U.copy()
    for pin in A.extra:
        req = requested_index(A.M,pin)
        j,t = next((i,x) for i,(_,_,G) in enumerate(A.E)
                   for (x,_),a in G.items() if a==req)
        if j not in A.ports:
            raise ValueError("request is not on a link")
        A.U.append(f.plus(f.L(1+j),f.L(0,-t)))
    F = reduce_affine(np.array([
        [f.value(z,f.L(i+1)) for i in A.ports+[-1]]
        for z in A.U+[A.fix]]))
    if F is None:
        return False
    A.H = A.V@F%3
    return A


def first(data):
    """A node is a pair of ports. Each external link joins two nodes."""
    incidence = defaultdict(list)
    for i,(_,ports,_) in enumerate(data):
        for j,e in enumerate(ports):
            incidence[e].append(2*i+j//2)
    adj = [set() for _ in data]
    pair = [[] for _ in range(2*len(data))]
    for a,b in incidence.values():
        adj[a//2].add(b//2)
        adj[b//2].add(a//2)
        pair[a].append(b)
        pair[b].append(a)
    tri = {i for i,N in enumerate(adj) if any(N & adj[j] for j in N)}
    marked = [2*i+j for i in tri for j in range(2)]
    seen = set(marked)
    for p in marked:
        for q in pair[p]:
            if q not in seen:
                marked.append(q)
                seen.add(q)
    return [2*i+int(2*i in seen) for i in range(len(data)) if i not in tri]


def greedy(A, *, preference=None, degree=3, log=None):
    if A is False:
        return False
    steps = first(A.D)
    omit = {i//2 for i in steps}
    if preference is None:
        preference = range(0,len(A.H),2)
    rest = [i for i in preference if i//2 not in omit]
    assert sorted((i//2) for i in steps+rest)==list(range(len(A.D)))
    for i in rest:
        for j in (i,i^1):
            if close(A.H,steps+[j],degree) is not None:
                steps.append(j)
                break
        else:
            if log is not None:
                log.extend(steps)
            return None
    if log is not None:
        log.extend(steps)
    W = A.word(steps)
    if W and any(W[abs(pin)]!=int(pin>0) for pin in A.extra):
        return None
    return W
