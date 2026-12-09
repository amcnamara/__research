"""Certify recursive orders from paths in the original quotient and an independent strip transfer."""

from fractions import Fraction
from random import Random
from unittest.mock import patch

import networkx as nx

import contracting_clean_phases_in_buffered_planar_sat as charts
from check_original_vertex_additions_on_two_error_planar_sat_frames import cubic_ladder


def filled_boundary(graph, order):
    """A surviving vertex is a neighbor iff an original path to it has only forgotten interiors."""
    assert len(order) == len(graph) and set(order) == set(graph)
    past = set()
    result = {}
    for v in order:
        visited = {v}
        todo = [v]
        boundary = set()
        while todo:
            current = todo.pop()
            for neighbor in graph[current]:
                if neighbor in visited:
                    continue
                if neighbor not in past:
                    boundary.add(neighbor)
                else:
                    visited.add(neighbor)
                    todo.append(neighbor)
        result[v] = tuple(sorted(boundary))
        past.add(v)
    return result


def spin_law(graph, field, q=Fraction(1,3)):
    n = len(graph)
    sites = tuple(range(n+12*graph.number_of_edges()))
    return charts.ContractedSpinLaw(graph,sites,tuple(graph.edges()),dict.fromkeys(sites,0),field,q)


def combine(left, right):
    return left[0]+right[0], left[1]*right[1]


def optimum(candidates):
    feasible = [(cost,count) for cost,count in candidates if count]
    if not feasible:
        return 0,0
    best = min(cost for cost,_ in feasible)
    return best,sum(count for cost,count in feasible if cost==best)


def strip_transfer(law, columns, cyclic, clean=()):
    """Four rung states. Keep the start state only for the cyclic closure."""
    labels = {v:(i,j) for i,col in enumerate(columns) for j,v in enumerate(col)}
    assert len(labels)==law.n
    local = [[(sum(-((s>>j)&1)*(1+4*((law.field>>v)&1)) for j,v in enumerate(col)),1)
              for s in range(4)] for col in columns]
    links = [[[(0,1) for _ in range(4)] for _ in range(4)] for _ in columns]
    opposite = {frozenset(edge) for edge in clean}
    for (a,b),table in zip(law.ends,law.local,strict=True):
        if frozenset((a,b)) in opposite:
            table = [(0,0),table[1],table[2],(0,0)]
        i,u = labels[a]
        j,v = labels[b]
        if i==j:
            for s in range(4):
                local[i][s] = combine(local[i][s],table[2*((s>>u)&1)+((s>>v)&1)])
        else:
            if (j+1)%len(columns)==i:
                i,j,u,v = j,i,v,u
                table = [table[0],table[2],table[1],table[3]]
            assert (i+1)%len(columns)==j
            for s in range(4):
                for t in range(4):
                    links[i][s][t] = combine(links[i][s][t],table[2*((s>>u)&1)+((t>>v)&1)])
    endstates = []
    for first in range(4):
        data = {first:local[0][first]}
        for i in range(1,len(columns)):
            data = {t:combine(local[i][t],optimum([combine(x,links[i-1][s][t])
                                                  for s,x in data.items()]))
                    for t in range(4)}
        endstates.extend(combine(x,links[-1][s][first]) if cyclic else x for s,x in data.items())
    return optimum(endstates)


def verify_chart(graph, order, chart, expected):
    bags = filled_boundary(graph,order)
    for v,neighbors,choices in chart.steps:
        assert bags[v]==neighbors
        assert len(choices)==1 << len(neighbors)
        assert all(0 < a+b <= (1 << expected) for a,b in choices)
    width = max(map(len,bags.values()))
    assert chart.width==width
    return sum(2 << len(b) for b in bags.values())


def chart_with_trace(law, graph, width, offered=None, labels=None):
    sizes = []
    marked = []
    original = charts.balanced_mark_separator
    def recorded(current, marks, bound):
        cut = original(current,marks,bound)
        assert len(marks)==3*(bound+2) and len(cut)<=bound+1
        for comp in nx.connected_components(current.subgraph(set(current)-cut)):
            assert len(comp.intersection(marks)) <= 2*len(marks)//3
        sizes.append(len(current))
        marked.append((len(marks),len(cut)))
        return cut
    actual_fill = charts.fill_order
    measured = []
    def trace_fill(g,order=None):
        # Only the warm start can be replaced. Both widths are genuinely computed.
        trial = offered if order is None and offered is not None else order
        proposed,w = actual_fill(g,trial)
        assert w==max(map(len,filled_boundary(g,proposed).values()))
        measured.append(w)
        return proposed,w
    with patch.object(charts,"balanced_mark_separator",recorded), patch.object(charts,"fill_order",trace_fill):
        chart=charts.GroundChart(law,tuple(range(law.n)) if labels is None else labels,width)
    assert len(measured)==2 and measured[0]>width and measured[1]<=4*width+7 and sizes
    order = [v for v,_,_ in chart.steps]
    entries = verify_chart(graph,order,chart,law.N)
    return chart,measured,sizes,marked,entries


def natural_fallback():
    k=40
    graph=nx.circular_ladder_graph(k)
    sites=[(j,k+j) for j in range(k)]
    order=[v for col in sites[1:]+sites[:1] for v in col]
    assert max(map(len,filled_boundary(graph,order).values()))==4
    a,b=next(iter(graph.edges()))
    law=spin_law(graph,(1<<a)|(1<<b))
    assert law.groups==((),) and law.width_bound==126
    chart,measured,sizes,marked,entries=chart_with_trace(law,graph,4)
    assert len(sizes)>=3 and min(sizes)>18 and measured[0]==5
    assert (chart.floor,chart.count)==strip_transfer(law,sites,True)
    for seed in range(12):
        assert law.old_price(chart.draw_old(Random(seed)))[0]==chart.floor
    return len(graph),measured,sizes,marked,entries,chart.count.bit_length()


def registered_bound():
    k=290
    base,_=cubic_ladder(k)
    by_distance=sorted(base,key=lambda v:(abs(v//2-k//2),v//2,v%2))
    rename={v:i for i,v in enumerate(by_distance)}
    graph=nx.relabel_nodes(base,rename)
    sites=[(rename[2*j],rename[2*j+1]) for j in range(k)]
    good=[v for col in sites for v in col]
    assert max(map(len,filled_boundary(graph,good).values()))==2
    a,b=next(iter(graph.edges()))
    law=spin_law(graph,(1<<a)|(1<<b))
    assert law.width_bound==126 and len(law.groups)==7 and all(law.groups)
    chosen = 1
    group = law.groups[chosen]
    labels = charts.quotient_labels(law.n,group)
    quotient = nx.Graph()
    quotient.add_nodes_from(labels)
    quotient.add_edges_from((labels[u],labels[v]) for u,v in law.ends if labels[u]!=labels[v])
    assert len(quotient)>3*(law.width_bound+2)
    bad=list(dict.fromkeys(labels[col[shore]] for shore in range(2) for col in sites))
    chart,measured,sizes,marked,entries=chart_with_trace(law,quotient,law.width_bound,bad,labels)
    assert (chart.floor,chart.count)==strip_transfer(law,sites,False,group)
    direct=law.charts[chosen]
    assert (chart.floor,chart.count)==(direct.floor,direct.count)
    return (len(graph),len(quotient),law.N,len(group),direct.width,measured,sizes,marked,
            entries,chart.count.bit_length())


if __name__=="__main__":
    print("natural failure at certified strip width",natural_fallback(),flush=True)
    print("registered bound, genuine high-width warm start",registered_bound(),flush=True)
