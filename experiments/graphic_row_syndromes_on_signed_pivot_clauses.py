"""Recover a labelled graphic row syndrome and decode by a minimum T-join."""

from dataclasses import dataclass
import os
import subprocess

import networkx as nx

from interpolating_a_basis_of_the_original_pivot_parities import form_basis,insert,odd_target
from signed_population_classes_on_robust_row_inputs import loss


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def row_check(rows):
    """A full left-nullspace matrix, stored as one integer column per original row."""
    names,masks,basis,reps = form_basis(rows)
    keep = set(basis)
    columns = [0]*len(rows)
    dimension = 0
    for e in range(len(rows)):
        if e in keep:
            continue
        bit = 1 << dimension
        dimension += 1
        columns[e] = bit
        for j in indices(reps[e]):
            columns[basis[j]] |= bit
    return names,masks,columns,dimension


def graphic_edges(columns,dimension,recognizer=None,force_recognition=False):
    """Realize [I|D] using the Bixby-Wagner implementation, and verify its row transform."""
    if dimension==0:
        return [(0,0)]*len(columns)
    masks = set(columns)
    units = [1 << i for i in range(dimension)]
    if not set(units)<=masks:
        raise ValueError("expected a standard binary representation")
    extra = sorted(m for m in masks if m.bit_count()>=2)
    if not extra or (not force_recognition and all(m.bit_count()<=2 for m in extra)):
        ends = {m:tuple(indices(m)) for m in extra}
        ends.update((m,(i,dimension)) for i,m in enumerate(units))
    else:
        exe = recognizer or os.environ.get("CMR_GRAPHIC","cmr-graphic")
        entries = [f"{i+1} {j+1} 1" for j,m in enumerate(extra) for i in indices(m)]
        matrix = "\n".join([f"{dimension} {len(extra)} {len(entries)}",*entries,""])
        run = subprocess.run([exe,"-","-i","sparse","-G","-"],input=matrix,text=True,
                             capture_output=True,check=True)
        if "Matrix is NOT graphic." in run.stderr:
            return None
        if "Matrix IS graphic." not in run.stderr:
            raise ValueError("the graph recognizer returned no decision")
        ends = {}
        for line in run.stdout.splitlines():
            u,v,label = line.split()
            m = (units if label[0]=="r" else extra)[int(label[1:])-1]
            ends[m] = int(u),int(v)
    vertex = {v:i for i,v in enumerate(sorted({u for e in ends.values() for u in e}))}
    def incidence(edge):
        u,v = edge
        return (1 << vertex[u]) ^ (1 << vertex[v])
    transformed = [incidence(ends[m]) for m in units]
    echelon = {}
    for boundary in transformed:
        insert(echelon,boundary,0)
    if len(echelon)!=dimension:
        raise ArithmeticError("returned forest edges are dependent")
    for m in extra:
        predicted = 0
        for i in indices(m):
            predicted ^= transformed[i]
        if incidence(ends[m])!=predicted:
            raise ArithmeticError("row labels do not realize the original syndrome")
    root = next(iter(vertex))
    ends[0] = root,root
    return [ends[m] for m in columns]


def minimum_join(edges,targets,weights=None):
    graph = nx.Graph()
    odd = set()
    if weights is not None and (len(weights) != len(edges) or any(w < 0 for w in weights)):
        raise ValueError("each labelled edge needs a nonnegative weight")
    for e,((u,v),rhs) in enumerate(zip(edges,targets)):
        if u==v:
            continue
        weight = 1 if weights is None else weights[e]
        if not graph.has_edge(u,v) or weight < graph[u][v]["weight"]:
            graph.add_edge(u,v,row=e,weight=weight)
        if rhs:
            odd.symmetric_difference_update((u,v))
    errors = set()
    for component in nx.connected_components(graph):
        terminals = sorted(odd & component)
        if not terminals:
            continue
        distances = nx.Graph()
        for j,u in enumerate(terminals):
            lengths = (nx.single_source_shortest_path_length(graph,u) if weights is None else
                       nx.single_source_dijkstra_path_length(graph,u,weight="weight"))
            for v in terminals[j+1:]:
                distances.add_edge(u,v,weight=lengths[v])
        matching = nx.min_weight_matching(distances)
        if len(matching)*2!=len(terminals):
            raise ArithmeticError("a component has an odd boundary")
        for u,v in matching:
            path = nx.shortest_path(graph,u,v,weight=None if weights is None else "weight")
            errors.symmetric_difference_update(graph[a][b]["row"] for a,b in zip(path,path[1:]))
    return errors


@dataclass
class Decoding:
    dimension: int
    errors: set
    word: dict
    loss: int


def word_with_parities(names,masks,labels):
    """Recover one old word from a consistent evaluation of all original row vectors."""
    eq = {}
    for m,t in zip(masks,labels):
        if not insert(eq,m,t):
            raise ArithmeticError("the proposed row labels are inconsistent")
    assignment = 0
    for i,(m,b) in sorted(eq.items()):
        if ((m&assignment).bit_count()%2)^b:
            assignment |= 1 << i
    return {v:assignment>>i & 1 for i,v in enumerate(names)}


def decode(rows,recognizer=None,force_recognition=False):
    """Return minimum parity error and a literal word, or None for a nongraphic matroid."""
    rows = tuple(tuple(r) for r in rows)
    if any(len(r)!=3 or len({abs(v) for v in r})!=3 or 0 in r for r in rows):
        raise ValueError("each row must be a proper signed triple")
    names,masks,columns,dimension = row_check(rows)
    edges = graphic_edges(columns,dimension,recognizer,force_recognition)
    if edges is None:
        return None
    targets = [odd_target(r) for r in rows]
    errors = minimum_join(edges,targets)
    word = word_with_parities(names,masks,[b ^ (i in errors) for i,b in enumerate(targets)])
    actual = {i for i,(r,b) in enumerate(zip(rows,targets)) if sum(word[abs(v)] for v in r)%2!=b}
    value = loss(rows,word)
    if actual!=errors or value>len(errors):
        raise ArithmeticError("decoded word failed its literal certificate")
    return Decoding(dimension,errors,word,value)
