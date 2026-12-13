"""Exact tests for unequal copies of the public three-choice exclusions.

Without scopes strict excludes every independent set of size n/3.
With disjoint recovered scopes it excludes a choice of one per scope.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil, gcd

import networkx as nx
import numpy as np

from reading_both_capacity_trials_at_a_hidden_switch import (
    inspect as regular, integer_test, modulo,
)


def scope_partition(g, demands):
    if demands is None:
        return None
    vertices = set(g)
    parts = [set(t) & vertices for t in demands]
    parts = [t for t in parts if t]
    if (any(len(t) != 3 for t in parts) or 3*len(parts) != len(g) or
            set().union(*parts) != set(g)):
        raise ValueError("disjoint recovered triples required")
    return parts


def quotient(g):
    buckets = defaultdict(list)
    for x in g:
        buckets[frozenset(g[x])].append(x)
    groups = {min(v):set(v) for v in buckets.values()}
    return g.subgraph(groups.keys()).copy(), groups


def quota(groups, demands):
    """Fewest classes needed by total size or by compulsory scope weights."""
    sizes = sorted(map(len,groups.values()),reverse=True)
    need = sum(sizes)//3
    first = 0
    while need > 0:
        need -= sizes[first]
        first += 1
    if demands is None:
        return first
    price = {v:F(1,len(c)) for c in groups.values() for v in c}
    return max(first,ceil(sum(min(price[v] for v in t) for t in demands)))


def projected(g, demands):
    h, groups = quotient(g)
    n = len(h)
    ds = {d for _,d in h.degree}
    if n == len(g) or n%3 or len(ds) != 1 or not h.size():
        return "outside",[]
    z = quota(groups,demands)
    d, = ds
    if z < n//3 and n <= 2000:
        # Integer shift <= the strict ratio threshold. A failed numerical
        # proposal never certifies a rejection.
        t = 2*d*z//(n-z)
        if 2 < t <= 10**6:
            a = 2*nx.to_numpy_array(h,dtype=np.int64,weight=None)
            if integer_test(a+t*np.eye(n,dtype=np.int64)):
                return "strict",[]
    if n >= 10**6:
        return "outside",[]
    label, candidates = regular(h)
    if label == "strict" and z >= n//3:
        return "strict",[]
    hits = [set().union(*(groups[v] for v in a)) for a in candidates]
    hits = [a for a in hits if 3*len(a)==len(g)]
    if not hits:
        return "outside",[]
    exact = False
    if demands is not None and label == "equality":
        size = {v:len(c) for c in groups.values() for v in c}
        exact = all(len({size[v] for v in t})==1 for t in demands)
    return ("equality" if exact else "trial"), hits


def multiplicities(g, parts):
    """Infer vertical links from the graph of interactions between demands."""
    owner = {v:i for i,t in enumerate(parts) for v in t}
    links = nx.Graph()
    links.add_nodes_from(range(len(parts)))
    for v,w in g.edges:
        i,j = owner[v],owner[w]
        if i == j:
            return None
        links.add_edge(i,j)
    vertical = {frozenset((i,j)) for i,j in links.edges
                if len(links[i].keys() & links[j].keys()) == 5}
    if not vertical:
        return None
    horizontal = links.copy()
    horizontal.remove_edges_from([tuple(t) for t in vertical])
    patterns = [frozenset(horizontal[i]) for i in horizontal]
    counts = Counter(patterns)
    base = gcd(*counts.values())
    mult = {v:counts[patterns[i]]//base for v,i in owner.items()}
    return owner,vertical,mult


def weighted_matrix(g, demands):
    """Integral diagonal congruence of D_W + 2W. Decline nonintegral data."""
    info = multiplicities(g,demands)
    if info is None:
        return None
    owner,vertical,mult = info
    nodes = sorted(g)
    loc = {v:i for i,v in enumerate(nodes)}
    scale = [mult[v] for v in nodes]
    diagonal = [F(0)]*len(nodes)
    a = [[0]*len(g) for _ in g]
    for v,w in g.edges:
        u = frozenset([owner[v],owner[w]])
        i,j = loc[v],loc[w]
        r,s = scale[i],scale[j]
        if u in vertical and r != s:
            return None
        weight = r if u in vertical else 1
        a[i][j] = a[j][i] = 2*weight
        diagonal[i] += F(r*weight,s)
        diagonal[j] += F(s*weight,r)
    if any(x.denominator != 1 or x <= 0 for x in diagonal):
        return None
    if any(len({diagonal[loc[v]] for v in t}) != 1 for t in demands):
        return None
    for i,x in enumerate(diagonal):
        a[i][i] = int(x)
    return nodes,scale,a


def exact_pd(a):
    """Check positivity by leading principal minors with no division rounding."""
    b = [row.copy() for row in a]
    prev = 1
    for i in range(len(b)):
        pivot = b[i][i]
        if pivot <= 0:
            return False
        for j in range(i+1,len(b)):
            for k in range(j,len(b)):
                value,rem = divmod(pivot*b[j][k]-b[i][j]*b[i][k],prev)
                assert rem == 0
                b[j][k] = value
        prev = pivot
    return True


def shifted(a):
    """Propose a square for A-I, certify the residual against A itself."""
    n = len(a)
    if n > 4096 or np.max(np.abs(a)) > 10**6:
        return False
    try:
        raw = np.linalg.cholesky(a - np.eye(n))
    except np.linalg.LinAlgError:
        return False
    s = 1 << 16
    c = np.rint(raw*s)
    if not np.isfinite(c).all() or np.max(abs(c)) > 10**7:
        return False
    # n*10^14 + 10^6*2^32 < 2^60 for the admitted matrices.
    v = c.astype(np.int64)
    residual = a*s*s - v@v.T
    if n*int(np.max(abs(residual))) >= 1 << 61:
        return False
    return bool((2*residual.diagonal() > abs(residual).sum(axis=0)).all())


def certified(a):
    if len(a) <= 2000 and max(map(max,a)) <= 10**6:
        m = np.array(a,dtype=np.int64)
        if shifted(m) or integer_test(m):
            return True
    return exact_pd(a)


def partition(nodes, scale, a, proposal):
    if proposal is None or len(set(proposal)) != 3:
        return None
    blocks = defaultdict(list)
    for i,k in enumerate(proposal):
        blocks[k].append(i)
    if any(len(c)*3 != len(a) for c in blocks.values()):
        return None
    co = {i:j for j,c in enumerate(blocks.values()) for i in c}
    for i,row in enumerate(a):
        residual = [F(0),F(0),F(0)]
        for j,u in enumerate(row):
            if u:
                residual[co[j]] += F(u,scale[j])
        if len(set(residual)) != 1:
            return None
    # For the three centered class columns B, B B^T is 6 within a class
    # and -3 across classes, positive on the two kernel directions.
    augmented = [[v+(6 if co[i] == co[j] else -3) for j,v in enumerate(row)]
                 for i,row in enumerate(a)]
    label = "equality" if certified(augmented) else "trial"
    return label,[{nodes[i] for i in c} for c in blocks.values()]


def inspect(g, demands=None):
    if (not g or len(g)%3 or g.is_multigraph() or g.is_directed() or
            nx.number_of_selfloops(g) or any("weight" in data for _,_,data in g.edges(data=True))):
        return "outside",[]
    parts = scope_partition(g,demands)
    if len({d for _,d in g.degree}) == 1:
        return regular(g)
    outcome = projected(g,parts)
    if outcome[0] != "outside" or parts is None:
        return outcome
    data = weighted_matrix(g,parts)
    if data is None:
        return "outside",[]
    nodes,scale,a = data
    if len(a) <= 2000 and max(map(max,a)) <= 10**6:
        M = np.array(a,dtype=np.int64)
        if shifted(M) or integer_test(M):
            return "strict",[]
        raw = modulo(M)
        if raw is not None:
            proposed = [tuple((int(x)*s)%1009 for x in r) for r,s in zip(raw,scale)]
            hit = partition(nodes,scale,a,proposed)
            if hit is not None:
                return hit
    if exact_pd(a):
        return "strict",[]
    from sympy import Matrix
    basis = Matrix(a).nullspace()
    if len(basis)==2:
        keys = [tuple(x*s for x in row) for row,s in zip(zip(*basis),scale)]
        hit = partition(nodes,scale,a,keys)
        if hit is not None:
            return hit
    return "outside",[]
