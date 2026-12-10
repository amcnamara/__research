"""Positive plane-dual constraints for an unlocated near-matching in a public bipartite host."""

import networkx as nx

from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_words_from_unlocated_matchings_in_public_squares import cut_from_reference_failures


def face_sides(graph):
    planar, embedding = nx.check_planarity(graph)
    if not planar:
        raise ValueError("the public reference support must be planar")
    sides = {}
    seen = set()
    count = 0
    for u,v in embedding.edges:
        if (u,v) in seen:
            continue
        walk = embedding.traverse_face(u,v,seen)
        for a,b in zip(walk,walk[1:]+walk[:1],strict=True):
            sides[a,b] = count
        count += 1
    return count,sides


def dual_obstructions(c, count, edges):
    """Test negative cycles and the one tightened reverse bound for each actual primal edge.

    An edge (right, left, y, m) has reference occupation m. Its upper bound is
    1−m−y and its reverse bound is m. Optional shortcuts are controlled directly by y.
    """
    outgoing = [[] for _ in range(count)]
    from_face = [[] for _ in range(count)]
    for right,left,y,m in edges:
        outgoing[right].append((left,1-m,c.one))
        outgoing[right].append((left,-m,y))
        outgoing[left].append((right,m,c.one))
        from_face[right].append((left,y,-m))
    negative = c.zero
    forced_failure = {}
    for start in range(count):
        # States are (end face, integer weight), with walks using at most the current
        # number of darts. Parallel opposite-bound darts and dual loops are retained.
        paths = {(start,0):c.one}
        for _ in range(count):
            following = paths.copy()
            for (u,weight), possible in paths.items():
                for v,delta,enabled in outgoing[u]:
                    target = v,weight+delta
                    following[target] = c.either(following.get(target,c.zero),
                                                 c.both(possible,enabled))
            paths = following
        negative = c.either(negative,c.fold(14,(w for (v,k),w in paths.items()
                                                if v==start and k<0),0))
        for left,y,bound in from_face[start]:
            forced_failure[y] = c.fold(14,(w for (v,k),w in paths.items()
                                           if v==left and k<=bound),0)
    return negative,forced_failure


def punctured_obstructions(c, n, graph, free_row, free_col):
    """One public row/column puncture; missing dictionary entries cannot occur in a matching."""
    minor = graph.copy()
    minor.remove_nodes_from((free_row,n+free_col))
    reference = nx.bipartite.maximum_matching(minor,top_nodes=set(range(n))-{free_row})
    if len(reference) != len(minor):
        return c.one, {}
    negative = c.zero
    forced = {}
    for vertices in nx.connected_components(minor):
        component = minor.subgraph(vertices)
        count, sides = face_sides(component)
        edges = []
        for a,b in component.edges:
            i,j = (a,b) if a<n else (b,a)
            cell = n*i+j-n
            edges.append((sides[i,j],sides[j,i],cell,int(reference[i]==j)))
        bad, prices = dual_obstructions(c,count,edges)
        negative = c.either(negative,bad)
        forced.update(prices)
    return negative,{e:c.either(negative,w) for e,w in forced.items()}


def public_graph(n, support):
    if n < 1:
        raise ValueError("expected positive shore size")
    graph = nx.Graph()
    graph.add_nodes_from(range(2*n))
    for i,j in support:
        if i not in range(n) or j not in range(n):
            raise ValueError("public support edge outside the named shores")
        graph.add_edge(i,n+j)
    if not nx.check_planarity(graph)[0]:
        raise ValueError("the public reference support must be planar")
    return graph


def planar_reference_failures(c, n, graph):
    no_row, no_col = [c.one]*n, [c.one]*n
    no_edge = [c.one]*(n*n)
    for i in range(n):
        for j in range(n):
            bad, forced = punctured_obstructions(c,n,graph,i,j)
            no_row[i] = c.both(no_row[i],bad)
            no_col[j] = c.both(no_col[j],bad)
            for e, price in forced.items():
                no_edge[e] = c.both(no_edge[e],price)
    return no_row,no_col,no_edge


def planar_cut(n, support):
    """H is public; its rotations and reference permutations depend only on H.

    Every Y cell is an original positive input. Correctness assumes that the
    realized subgraph of H contains an (n−1)-matching.
    """
    c = GateList(n*n)
    graph = public_graph(n,support)
    return cut_from_reference_failures(c,n,*planar_reference_failures(c,n,graph))
