"""Cubic graphs with ordered half-edges and their three-class Latin exchanges."""
from itertools import product

import networkx as nx

from linear_positive_triples_on_a_programmable_prism import Split


def routing(graph):
    if any(d!=3 for _,d in graph.degree) or graph.is_multigraph():
        raise ValueError("expected a simple cubic graph")
    return {(i,j):(u,list(graph[u]).index(i))
            for i in graph for j,u in enumerate(graph[i])}


def exchange(route,tags):
    """Exchange the color-c token of local rotation tags[i][c] with its partner."""
    size = len(tags)
    ports = set(product(range(size),range(3)))
    if set(route)!=ports or any(i==route[i,j][0] or route[route[i,j]]!=(i,j) for i,j in ports):
        raise ValueError("expected three distinct paired ports per block")
    triples = []
    for i,x,y in product(range(size),range(3),range(3)):
        c = (x+y)%3
        u,v = route[i,c] if tags[i][c]==(y-x)%3 else (i,c)
        triples.append((3*i+x,3*i+y,3*u+v))
    return tuple(triples)


def parallel():
    return {(i,j):(1-i,j) for i,j in product(range(2),range(3))}


def ordered_program(triples,marker,default):
    """Install the default-true positions and an unselected marker. Return the slot dictionary."""
    if marker in default:
        raise ValueError("this port needs the marker to be off at the default")
    rows = []
    for color in range(3):
        classes = {}
        for i,t in enumerate(triples):
            classes.setdefault(t[color],[]).append(i)
        if color==0:
            first = classes.pop(triples[marker][0])
            rows.append(first)
        rows.extend(classes.values())
    rows = tuple(tuple(i+1 for i in sorted(row,key=lambda e:(e not in default,e!=marker)))
                 for row in rows)
    g = Split(rows,by_color=True)
    assert g.rows[0][1]==marker+1
    w = sum(1<<e for e in default)
    assert g.lift(w)==g.program.default and g.decode(g.program.default)==w
    return g


def small_pair():
    # Row zero, column one is the marked edge of rotation one. The default selects rotation zero.
    route = parallel()
    for tags in [((0,1,2),(0,1,2)),((0,1,1),(0,1,2))]:
        triples = exchange(route,tags)
        default = {9*i+4*j for i in (0,1) for j in (0,1,2)}
        yield triples,1,ordered_program(triples,1,default)
