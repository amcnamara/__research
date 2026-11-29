"""Construct separated layer contacts and dilute exterior density while retaining the original defect counts."""

from collections import defaultdict

import networkx as nx

from a_satisfiable_charge_on_a_whole_component_cover import conjugate_cayley_graph
from reading_three_sat_inside_a_fixed_compact_parity_fiber import BalancedRows
from whole_component_pivot_laws import model_from_rows


def regular_bipartite(degree,girth):
    base = conjugate_cayley_graph(degree,girth=girth)
    cover = nx.tensor_product(base,nx.path_graph(2))
    nodes = nx.node_connected_component(cover,next(iter(cover)))
    return cover.subgraph(nodes).copy()


def separated_slots(cell,girth):
    L = len(cell)
    contact = regular_bipartite(L,16*girth+4)
    left = sorted(v for v in contact if v[1] == 0)
    right = sorted(v for v in contact if v[1] == 1)
    index = {v:i for i,v in enumerate(right)}
    slots = [tuple(sorted(index[v] for v in contact[u])) for u in left]
    allowed = set(right)
    for v in contact[left[0]]:
        allowed.difference_update(nx.single_source_shortest_path_length(contact,v,cutoff=2*girth))
    extra = []
    for v in right:
        if v in allowed:
            extra.append(index[v])
            allowed.difference_update(nx.single_source_shortest_path_length(contact,v,cutoff=2*girth))
            if len(extra) == L:
                break
    if len(extra) != L:
        raise ArithmeticError("the girth ball bound did not supply a separated second terminal layer")
    return slots,tuple(extra)


def separated_cell(girth):
    if girth < 4 or girth%2:
        raise ValueError("the explicit inner cell uses even degree at least four")
    cell = nx.convert_node_labels_to_integers(regular_bipartite(girth,girth))
    slots,extra = separated_slots(cell,girth)
    return cell,slots,extra


def bounded_four_color_graph(three_color_graph):
    G = nx.convert_node_labels_to_integers(three_color_graph)
    if not G or G.is_multigraph() or nx.number_of_selfloops(G):
        raise ValueError("a nonempty simple three-color instance is required")
    universal = len(G)
    G.add_node(universal)
    G.add_edges_from((universal,i) for i in range(universal))
    out = nx.Graph()
    contacts = {}
    for v in G:
        copies = []
        for w in sorted(G[v]):
            site = len(out)
            out.add_node(site)
            contacts[v,w] = site
            copies.append(site)
        for a,b in zip(copies,copies[1:]):
            triangle = range(len(out),len(out)+3)
            out.add_edges_from((i,j) for i in triangle for j in triangle if i < j)
            out.add_edges_from((site,i) for site in (a,b) for i in triangle)
    out.add_edges_from((contacts[v,w],contacts[w,v]) for v,w in G.edges)
    if not nx.is_connected(out) or max(dict(out.degree).values()) > 7:
        raise ArithmeticError("the four-color equality chains have a wrong terminal degree")
    return out


def dense_rows(exterior,incident_pivots,half=15):
    """Each component contains the same simple exterior graph and one contact per edge."""
    edges = tuple(sorted(tuple(sorted(e)) for e in exterior.edges))
    owners = defaultdict(list)
    for c,pivots in enumerate(incident_pivots):
        if len(pivots) != len(edges) or len(set(pivots)) != len(pivots):
            raise ValueError("the named socket list must index exactly the exterior edges")
        for j,tag in enumerate(pivots):
            owners[tag].append((c,j))
    if any(len(positions) != 2*half for positions in owners.values()):
        raise ValueError("dense component contacts must give every pivot its full degree")
    labels = {}
    for p,ports in enumerate(owners.values(),1):
        for j,coord in enumerate(ports):
            labels[coord] = p if j < half else -p
    next_name = len(owners)+1
    rows = []
    for c,_ in enumerate(incident_pivots):
        names = {v:next_name+i for i,v in enumerate(sorted(exterior))}
        next_name += len(names)
        for j,(a,b) in enumerate(edges):
            p = labels[c,j]
            # At pivot zero and every exterior one there are one or three true literals.
            rows.append((p,names[a],-names[b] if p > 0 else names[b]))
    model = model_from_rows(rows,half)
    if not nx.is_connected(model.interaction):
        raise ValueError("the dense block must be connected")
    return model.rows


def dense_high_girth_source(degree,girth):
    if degree < 120 or degree%120:
        raise ValueError("choose an exterior degree divisible by 120")
    exterior = conjugate_cayley_graph(degree,girth=girth)
    r = exterior.number_of_edges()
    bipartite = regular_bipartite(r,girth)
    sockets = nx.Graph()
    for u in bipartite:
        if u[1] == 0:
            for j,v in enumerate(sorted(bipartite[u])):
                sockets.add_edge(('p',u,j//30),('c',v))
    nodes = nx.node_connected_component(sockets,next(iter(sockets)))
    components = sorted(node for node in nodes if node[0] == 'c')
    return dense_rows(exterior,[tuple(sockets[c]) for c in components])


def attach_dense_rows(old,filler,copies,half=15):
    """Join a chain of disjoint constant odd fillers. Only a private old padding pair meets the chain."""
    if copies <= 0:
        return list(old)
    base = model_from_rows(old,half)
    dense = model_from_rows(filler,half)
    old_pad = next(sites for c,sites in base.sites.items() if len(base.by_component[c]) == 1)
    ports = [sites[0] for sites in dense.sites.values()]
    if len(ports) < 2:
        raise ValueError("two distinct dense components are needed to keep the joined components small")
    builder = BalancedRows(1+max(abs(v) for row in old for v in row),half)
    builder.rows = list(base.rows)
    last = old_pad[0]
    for _ in range(copies):
        names = {v:builder.fresh() for v in sorted({abs(v) for row in filler for v in row})}
        builder.rows.extend(tuple(names[abs(v)] if v > 0 else -names[abs(v)] for v in row) for row in filler)
        builder.rows.append((builder.fresh(),last,names[ports[0]]))
        last = names[ports[1]]
    return builder.finish()
