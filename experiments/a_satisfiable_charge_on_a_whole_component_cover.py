"""Attach a satisfiable balanced block whose signed ordinary odd equations sum to a contradiction."""

from collections import Counter, deque

import networkx as nx

from whole_component_pivot_laws import model_from_rows


def multiply_mod(left, right, modulus):
    a, b, c, d = left
    e, f, g, h = right
    return ((a*e+b*g) % modulus, (a*f+b*h) % modulus,
            (c*e+d*g) % modulus, (c*f+d*h) % modulus)


def has_short_relation(generators, modulus, limit):
    """Translation puts a short cycle at the identity; consecutive inverse letters cancel."""
    identity = (1, 0, 0, 1)
    stack = [(identity, -1, 0)]
    while stack:
        state, last, length = stack.pop()
        for j, generator in enumerate(generators):
            if last >= 0 and j == (last ^ 1):
                continue
            end = multiply_mod(state, generator, modulus)
            if end == identity:
                return True
            if length+1 < limit:
                stack.append((end, j, length+1))
    return False


def conjugate_cayley_graph(degree, modulus=None, *, girth=None):
    """Right action of A^i B A^-i and its inverses, choosing a certified finite modulus."""
    if degree < 4 or degree % 2:
        raise ValueError("a positive even degree at least four is needed")
    target = degree if girth is None else girth
    if target < 3:
        raise ValueError("the girth target must be at least three")
    generators = []
    for i in range(1, degree//2+1):
        # A=[[1,2],[0,1]], B=[[1,0],[2,1]].
        a, b, c, d = 1+4*i, -8*i*i, 2, 1-4*i
        generators.extend(((a, b, c, d), (d, -b, -c, a)))
    if modulus is None:
        bound = (3*(1+degree)**2)**target+2
        modulus = next(m for m in range(3, bound+1) if not has_short_relation(generators, m, target-1))
    elif girth is not None and has_short_relation(generators,modulus,target-1):
        raise ValueError("the supplied modulus does not attain the requested girth")
    identity = (1, 0, 0, 1)
    queue, labels = deque([identity]), {identity: 0}
    graph = nx.Graph()
    while queue:
        state = queue.popleft()
        for gen in generators:
            end = multiply_mod(state, gen, modulus)
            if end not in labels:
                labels[end] = len(labels)
                queue.append(end)
            graph.add_edge(labels[state], labels[end])
    if nx.number_of_selfloops(graph) or any(d != degree for _, d in graph.degree):
        raise ValueError("modulus identified generators")
    return graph


def attach_charged_cycles(rows, graph, half=15):
    """One ordinary bridge joins the received formula to the positive exterior cycles of graph."""
    model = model_from_rows(rows, half)
    degrees = Counter(abs(v) for _, a, b in model.rows for v in (a, b))
    attachment = next((v for v in sorted(degrees) if degrees[v]+1 != 2*half), None)
    if attachment is None or half < 2 or not graph or not nx.is_connected(graph):
        raise ValueError("expected an available exterior attachment and a connected simple core")
    if graph.is_multigraph() or nx.number_of_selfloops(graph) or min(d for _, d in graph.degree) < 3:
        raise ValueError("each vertex must have a simple exterior cycle")
    fresh = 1+max(abs(v) for row in model.rows for v in row)
    pivot = {frozenset((u, v)): i for i, (u, v) in enumerate(graph.edges, fresh)}
    fresh += len(pivot)
    core = []
    for u in sorted(graph):
        neighbors = sorted(graph[u])
        sites = range(fresh, fresh+len(neighbors))
        fresh += len(neighbors)
        for j, v in enumerate(neighbors):
            p = pivot[frozenset((u, v))]
            core.append((p if core else -p, sites[j], sites[(j+1) % len(sites)]))
    bridge = fresh
    fresh += 1
    added = core+[(bridge, attachment, core[0][1])]
    counts = Counter(p for p, _, _ in added)
    for p in (*pivot.values(), bridge):
        for sign in (p, -p):
            for _ in range(half-counts[sign]):
                added.append((sign, fresh, fresh+1))
                fresh += 2
    return list(model.rows)+added, tuple(core)


def attach_growing_charge(rows, half=15):
    """An explicit sublinear appendage at large size, with ordinary girth of order log log s."""
    size = len(rows)
    degree = 2*max(2, (size.bit_length().bit_length()+1)//2)
    return attach_charged_cycles(rows, conjugate_cayley_graph(degree), half)
