"""Use the strict and equality cases of the same real exclusion bound.

The modular calculation and floating Cholesky are shortcuts only. Each
decision has an integer certificate with deterministic exact fallback.
"""

from collections import Counter,defaultdict

import networkx as nx
import numpy as np

from real_capacity_from_signed_selector_scopes import positive_definite,restrict,windows


def integer_test(M):
    """Positive definiteness from strictly dominant integer residual."""
    n = len(M)
    scale = 1<<15
    if n>2000:
        return False
    try:
        raw = np.linalg.cholesky(M-0.125*np.eye(n))
    except np.linalg.LinAlgError:
        return False
    a = np.rint(raw*scale)
    if not np.isfinite(a).all() or np.max(abs(a))>10**6:
        return False
    c = a.astype(np.int64)
    bound = int(np.max(abs(c)))
    if n*(n*bound**2+scale**2*int(np.max(abs(M))))>=1<<61:
        return False
    residual = M*scale**2-c@c.T
    return bool((2*residual.diagonal()>abs(residual).sum(axis=0)).all())


def modulo(M,p=1009):
    """Propose kernel classes over one small prime."""
    A = M%p
    n = len(M)
    k = 0
    free = []
    pivot = []
    for j in range(n):
        active = np.flatnonzero(A[k:,j])
        if not len(active):
            free.append(j)
            if len(free)>2:
                return None
            continue
        i = k+active[0]
        A[[k,i]] = A[[i,k]]
        A[k,j:] = A[k,j:]*pow(int(A[k,j]),-1,p)%p
        idx = np.flatnonzero(A[k+1:,j])+k+1
        A[idx,j:] = (A[idx,j:]-A[idx,j,None]*A[k,j:])%p
        pivot.append(j)
        k += 1
    if len(free)!=2:
        return None
    X = np.zeros((n,2),dtype=np.int64)
    X[free,:] = np.eye(2,dtype=np.int64)
    for i in range(k-1,-1,-1):
        j = pivot[i]
        X[j] = (-A[i]@X)%p
    return list(map(tuple,X))


def classes(A,keys):
    if keys is None or len(set(keys))!=3:
        return None
    parts = defaultdict(list)
    for i,k in enumerate(keys):
        parts[k].append(i)
    if not all(3*len(part)==len(keys) for part in parts.values()):
        return None
    # Test the integer nullspace certificate. The three columns sum to zero.
    B = np.full((len(A),3),-1,dtype=np.int64)
    for j,part in enumerate(parts.values()):
        B[part,j] = 2
    if (A@B).any():
        return None
    return tuple(parts.values()),B


def inspect(g):
    n = len(g)
    nodes = sorted(g)
    ds = {k for _,k in g.degree}
    if len(ds)!=1 or not n or n%3:
        return "outside",[]
    d, = ds
    A = 2*nx.to_numpy_array(g,nodelist=nodes,dtype=np.int64) + d*np.eye(n,dtype=np.int64)
    if integer_test(A):
        return "strict",[]
    out = classes(A,modulo(A)) if n<10**6 else None
    if out is None:
        if positive_definite(g,d):
            return "strict",[]
        from sympy import Matrix
        kernel = Matrix(A).nullspace()
        if len(kernel)==2:
            out = classes(A,list(zip(*kernel)))
    if out is None:
        return "outside",[]
    parts,B = out
    # A direct Boolean check is sufficient even if another negative
    # direction exists. Claim the equality case only with a PSD proof.
    label = "equality" if integer_test(A+B@B.T) else "trial"
    return label,[{nodes[i] for i in cell} for cell in parts]


def solve(clauses):
    """Read the switch by frequency, then test each sign. A miss is inconclusive."""
    base = restrict(clauses,{})
    if base is None:
        return "impossible",None,[]
    counts = Counter(abs(i) for row in base[1] for i in row)
    if not counts:
        return "outside",None,[]
    j = max(counts,key=counts.get)
    attempts,answers = [],[]
    for bit in (0,1):
        view = restrict(clauses,{j:bit})
        if view is None:
            attempts.append(("units",))
            continue
        pins,left = view
        info = windows(left)
        if info is None:
            attempts.append(("parity",))
            continue
        graph,scopes = info
        status,candidates = inspect(graph)
        attempts.append((status,len(pins),len(left),len(scopes),len(graph),graph.size()))
        for hit in candidates:
            assignment = dict(pins)
            for label in graph:
                assignment[abs(label)] = int((label>0)==(label in hit))
            tail = restrict(clauses,assignment)
            if tail is None or tail[1]:
                continue
            word = {v:tail[0].get(v,0) for v in {abs(i) for row in clauses for i in row}}
            if all(any(word[abs(i)]==int(i>0) for i in c) for c in clauses):
                answers.append(word)
    if answers:
        return "verified",answers[0],attempts
    if all(r[0] in ("strict","units","parity") for r in attempts):
        return "impossible",None,attempts
    return "outside",None,attempts
