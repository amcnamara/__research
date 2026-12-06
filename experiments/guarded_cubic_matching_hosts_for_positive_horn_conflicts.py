"""Encode signed Boolean clauses as disjoint two-edge conflicts on a narrow cubic graph."""

from collections import defaultdict
from dataclasses import dataclass

import networkx as nx

from pair_projections_of_matchings_on_signed_horn_requests import matching_queries


def edge(a,b):
    return min(a,b), max(a,b)


@dataclass
class Piece:
    vertices: tuple
    sockets: tuple
    options: tuple


@dataclass
class Encoding:
    formula: tuple
    graph: nx.Graph
    variables: dict
    clauses: list
    guards: list
    sockets: dict
    names: dict
    conflicts: dict
    requests: list


def new_vertices(graph, size):
    vertices = tuple(range(len(graph),len(graph)+size))
    graph.add_nodes_from(vertices)
    return vertices


def cycle_piece(graph, length):
    vertices = new_vertices(graph, length)
    loop = tuple(edge(v,vertices[(i+1) % length]) for i,v in enumerate(vertices))
    graph.add_edges_from(loop)
    return Piece(vertices, vertices, loop)


def clause_piece(graph, arity):
    if arity == 2:
        cycle = cycle_piece(graph,4)
        return Piece(cycle.vertices, cycle.sockets, (cycle.options[0],cycle.options[-1]))
    assert arity == 3
    v,a,b,c,u,w = new_vertices(graph,6)
    graph.add_edges_from(((v,a),(v,b),(v,c),(a,c),(b,c),(a,u),(u,w),(w,b)))
    return Piece((v,a,b,c,u,w), (u,w), (edge(v,a),edge(v,b),edge(v,c)))


def connect(graph, left, right):
    g,t,a,b,c,d = new_vertices(graph,6)
    graph.add_edges_from(((g,left),(g,right),(g,t),(t,a),(t,b),(a,c),(a,d),(b,c),(b,d),(c,d)))
    return (g,t,a,b,c,d)


def guarded_host(formula):
    formula = tuple(map(tuple,formula))
    occurs = defaultdict(list)
    for j,row in enumerate(formula):
        if len(row) not in (2,3) or 0 in row or len(set(map(abs,row))) != len(row):
            raise ValueError("expected proper binary or ternary input clauses")
        for i,lit in enumerate(row):
            occurs[abs(lit)].append((j,i,lit < 0))
    if not occurs:
        raise ValueError("the source must contain a clause")
    graph = nx.Graph()
    variables = {v:cycle_piece(graph,2*max(2,len(occurs[v]))) for v in sorted(occurs)}
    clauses = [clause_piece(graph,len(row)) for row in formula]
    # On an exact-five ternary source there is a clause between consecutive
    # variable pieces, so one defective connecting guard can touch at most one variable.
    pieces = []
    var_pieces = list(variables.values())
    for i in range(max(len(var_pieces),len(clauses))):
        if i < len(var_pieces):
            pieces.append(var_pieces[i])
        if i < len(clauses):
            pieces.append(clauses[i])
    guards = []
    sockets = {}
    def add_guard(left,right):
        gadget = connect(graph,left,right)
        guards.append(gadget)
        sockets[left] = edge(left,gadget[0])
        sockets[right] = edge(right,gadget[0])
    for i,piece in enumerate(pieces):
        add_guard(piece.sockets[0], pieces[i-1].sockets[1])
        for left,right in zip(piece.sockets[2::2], piece.sockets[3::2], strict=True):
            add_guard(left,right)
    assert all(d == 3 for _,d in graph.degree()) and nx.is_connected(graph)
    names = {e:i for i,e in enumerate(sorted(edge(a,b) for a,b in graph.edges),1)}
    nx.set_edge_attributes(graph,names,"name")
    requests = [tuple(sorted(names[edge(v,w)] for w in graph[v])) for v in graph]
    conflicts = {}
    for v,occs in occurs.items():
        for i,(j,k,negative) in enumerate(occs):
            a = names[variables[v].options[2*i+negative]]
            b = names[clauses[j].options[k]]
            y = len(names)+len(conflicts)+1
            conflicts[y] = a,b
            requests.append((a,b,y))
    return Encoding(formula,graph,variables,clauses,guards,sockets,names,conflicts,requests)


def extend_old(source, bits):
    selected = set()
    for v,piece in source.variables.items():
        selected.update(source.names[e] for e in piece.options[bits[v]::2])
    for piece,row in zip(source.clauses,source.formula,strict=True):
        k = next((i for i,lit in enumerate(row) if bits[abs(lit)] ^ (lit < 0)),0)
        match = matching_queries(source.graph.subgraph(piece.vertices))
        matching = match({source.names[piece.options[k]]:1})
        selected.update(matching)
    for g,t,a,b,c,d in source.guards:
        selected.update(source.names[edge(u,v)] for u,v in ((g,t),(a,c),(b,d)))
    word = {v:int(v in selected) for v in source.names.values()}
    for slack,(a,b) in source.conflicts.items():
        word[slack] = 1 ^ word[a] ^ word[b]
    return word


def read_old(source, word):
    """Choose one active option per clause and vote on every damaged variable cycle."""
    def valid(piece):
        return (not any(word[source.names[source.sockets[v]]] for v in piece.sockets)
                and all(sum(word[source.names[edge(v,w)]] for w in source.graph[v]) == 1
                        for v in piece.vertices))
    bits = {}
    votes = defaultdict(list)
    for v,piece in source.variables.items():
        if valid(piece):
            bits[v] = 0 if word[source.names[piece.options[0]]] else 1
    for piece,row in zip(source.clauses,source.formula,strict=True):
        lit = next((l for l,e in zip(row,piece.options,strict=True) if word[source.names[e]]), None)
        if lit is not None:
            votes[abs(lit)].append(int(lit > 0))
    for v in source.variables.keys()-bits.keys():
        bits[v] = int(2*sum(votes[v]) > len(votes[v]))
    return bits
