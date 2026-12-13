"""Read disjoint occupied triples and bound a signed exclusion graph exactly."""

from collections import Counter
from itertools import combinations, product

import networkx as nx

from local_prime_equations_for_a_first_public_prism_pair import pins,reduce_rows


def norm(row):
    return tuple(sorted(row,key=abs))


def restrict(clauses,initial):
    start = pins(clauses)
    if start is None:
        return None
    for j,v in initial.items():
        if start.setdefault(j,v)!=v:
            return None
    return reduce_rows(clauses,start)


def windows(remaining):
    # Contract binary equalities including complements. Keep signed representatives.
    edges = {norm(row) for row in remaining if len(row)==2}
    equiv = nx.Graph()
    for i,j in edges:
        if (-i,-j) in edges:
            equiv.add_edge(i,-j)
            equiv.add_edge(-i,j)
    rep = {}
    for cell in nx.connected_components(equiv):
        if any(-i in cell for i in cell):
            return None
        leader = min(cell,key=abs)
        rep.update(dict.fromkeys(cell,leader))
    pairs = set()
    triples = set()
    for row in remaining:
        out = frozenset(rep.get(i,i) for i in row)
        if any(-i in out for i in out):
            continue
        if len(out)==2:
            pairs.add(frozenset(-i for i in out))
        if len(out)==3:
            triples.add(out)
    demands = [t for t in triples if all(frozenset(p) in pairs
                                       for p in combinations(t,2))]
    unique = Counter(v for t in demands for v in t)
    demands = [t for t in demands if all(unique[i]==1 for i in t)]
    graph = nx.Graph()
    owner = {i:t for t in demands for i in t}
    graph.add_nodes_from(owner)
    for a,b in pairs:
        if a in owner and b in owner and owner[a]!=owner[b]:
            graph.add_edge(a,b)
    return graph,demands


def positive_definite(g,d):
    """Test dI + 2A by fraction-free elimination on successive leading minors."""
    vertices = sorted(g)
    a = [[d if i==j else 2*int(j in g[i]) for j in vertices] for i in vertices]
    last = 1
    n = len(a)
    for i in range(n):
        p = a[i][i]
        if p<=0:
            return False
        for r in range(i+1,n):
            for j in range(r,n):
                v,rem = divmod(p*a[r][j]-a[r][i]*a[i][j],last)
                assert not rem
                a[r][j] = a[j][r] = v
        last = p
    return True


def test(clauses,initial):
    view = restrict(clauses,initial)
    if view is None:
        return "units"
    info = windows(view[1])
    if info is None:
        return "parity"
    graph,demands = info
    block = nx.Graph()
    block.add_edges_from(graph.edges)
    for t in demands:
        block.add_edges_from(combinations(t,2))
    for component in nx.connected_components(block):
        sub = graph.subgraph(component)
        groups = list(nx.connected_components(sub))
        if len(groups)*3<len(sub) and all(
            sub.subgraph(a).number_of_edges()==len(a)*(len(a)-1)//2 for a in groups):
            return "Hall"
        degrees = {k for _,k in sub.degree}
        if len(degrees)==1 and positive_definite(sub,next(iter(degrees))):
            return "spectrum"
    return "unknown"


def complete(clauses):
    raw = {abs(i) for row in clauses for i in row}
    init = {}
    calls = []
    while True:
        view = restrict(clauses,init)
        if view is None:
            return "impossible",{},calls
        fixed,left = view
        if not left:
            answer = {j:fixed.get(j,0) for j in raw}
            assert all(any(answer[abs(i)]==int(i>0) for i in c) for c in clauses)
            return "verified",answer,calls
        names = Counter(abs(i) for row in left for i in row)
        for j in sorted(names,key=lambda v:(-names[v],v)):
            for b in (0,1):
                reason = test(clauses,{**fixed,j:b})
                calls.append(reason)
                if reason!="unknown":
                    init = {**fixed,j:1-b}
                    break
            else:
                continue
            break
        else:
            return "outside",fixed,calls
