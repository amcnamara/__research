"""Half-clique as a balanced independent set in a graph with known labelled degrees."""

from itertools import combinations

from matched_components_at_the_clause_cutoff import maximum_matching


def adjacency(n,edges):
    graph = [set() for _ in range(n)]
    for a,b in edges:
        if not 0 <= a < n or not 0 <= b < n or a == b:
            raise ValueError("expected a simple graph")
        graph[a].add(b)
        graph[b].add(a)
    return graph


def regular_half(graph):
    """One side of each bipartite component in a regular even-order graph."""
    n = len(graph)
    degrees = {len(row) for row in graph}
    if n % 2 or len(degrees) != 1:
        raise ValueError("regular even-order graph required")
    if degrees == {0}:
        return tuple(range(n//2))
    colour = {}
    for root in range(n):
        if root in colour:
            continue
        colour[root] = 0
        queue = [root]
        for a in queue:
            for b in graph[a]:
                if b not in colour:
                    colour[b] = 1-colour[a]
                    queue.append(b)
                elif colour[b] == colour[a]:
                    return None
    found = tuple(v for v,b in colour.items() if not b)
    assert len(found) == n//2
    return found


def cubic_bipartite(size):
    if size % 2 or size < 6:
        raise ValueError("a cubic bipartite filler needs even order at least six")
    half = size//2
    return [(i,half+(i+shift)%half) for i in range(half) for shift in (0,1,2)]


def fixed_degree_padding(source,k,power=1):
    """Return the graph, the images of the source vertices, and a maximum padding word."""
    n = len(source)
    if n < 4 or n % 2 or any(len(r) != 3 for r in source) or not 0 <= k <= n//2 or power < 1:
        raise ValueError("need a cubic input and a threshold through half its size")
    edges = [(a,b) for a,row in enumerate(source) for b in row if a < b]
    fixed = []
    start = n
    for _ in range(n):
        edges.extend((start+a,start+b) for a in range(2) for b in range(2,5))
        fixed.extend(range(start+2,start+5))
        start += 5
    for i in range(n):
        if i < k:
            component = [*combinations(range(3),2),*combinations(range(3,6),2),
                         *((j,j+3) for j in range(3))]
            optimum = (0,4)
        else:
            component = cubic_bipartite(6)
            optimum = (0,1,2)
        edges.extend((start+a,start+b) for a,b in component)
        fixed.extend(start+j for j in optimum)
        start += 6
    size = start**power
    if size > start:
        edges.extend((start+a,start+b) for a,b in cubic_bipartite(size-start))
        fixed.extend(range(start,start+(size-start)//2))
    graph = adjacency(size,edges)
    order = sorted(range(size),key=lambda v:(len(graph[v]),v))
    label = {v:i for i,v in enumerate(order)}
    relabelled = [{label[w] for w in graph[v]} for v in order]
    return relabelled,tuple(label[v] for v in range(n)),tuple(label[v] for v in fixed)


def twice_cover_lp(graph,active):
    rows = {v:graph[v] & active for v in active}
    return len(maximum_matching(active,rows)[0])


def half_independent(graph):
    """Decide and return an actual half set. The stack branches only on positive LP debit."""
    n = len(graph)
    if n % 2:
        raise ValueError("half-set decision requires an even graph")
    all_sites = frozenset(range(n))
    root_lp = twice_cover_lp(graph,all_sites)
    stack = [(all_sites,frozenset(),root_lp,0)]
    nodes = splits = max_depth = 0
    while stack:
        active, cover, lower, depth = stack.pop()
        nodes += 1
        max_depth = max(max_depth,depth)
        if 2*len(cover)+lower > n:
            continue
        degrees = [(len(graph[v] & active),v) for v in active]
        degree, vertex = max(degrees,default=(0,0))
        if degree == 0:
            word = tuple(sorted(all_sites-cover)[:n//2])
            return word,(root_lp,nodes,splits,max_depth)
        neighbors = graph[vertex] & active
        options = []
        for forced,removed in (({vertex},{vertex}),(neighbors,neighbors | {vertex})):
            rest = active-removed
            after = twice_cover_lp(graph,rest)
            debit = 2*len(forced)+after-lower
            assert debit >= 0
            entry = (rest,cover | forced,after,depth)
            if debit == 0:
                # An LP optimum makes these choices integral. Persistency keeps an integer optimum.
                stack.append(entry)
                break
            if 2*(len(cover)+len(forced))+after <= n:
                options.append((rest,cover | forced,after,depth+1))
        else:
            splits += 1
            stack.extend(options)
    return None,(root_lp,nodes,splits,max_depth)


def absent_from_positive_neighbors(vertex,other,n,enabled,missing_degree):
    """Positive AND of ORs. The labelled absent degree is a public promise."""
    if missing_degree == 0:
        return False
    remaining = (v for v in range(n) if v not in (vertex,other))
    return all(any(enabled(vertex,v) for v in block)
               for block in combinations(remaining,missing_degree))
