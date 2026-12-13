"""A common marked two-ball. Move 99 vertices, retain the torus and all file sizes."""

from fractions import Fraction as F
from itertools import product
from math import prod

import networkx as nx

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_two_route_marker_odds_without_counting_prism_completions import flags,issue
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import (
    active_graph,weighted_bounds,
)
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from two_route_marker_odds_without_counting_prism_completions import marker_bounds,signed_coin
from which_weighted_prism_flags_need_the_eighth_layer import first_certified


def instance(t,high):
    assert t>=5
    g = nx.Graph([(0,1)])
    g.add_edges_from(product((0,1),range(2,7)))
    for i in range(20):
        g.add_edge(2+i//4,7+i)
    core = nx.convert_node_labels_to_integers(nx.grid_2d_graph(t,t,periodic=True),126)
    g.update(core)
    g.add_edge(7,126)
    if high:
        for leaf in range(27,126):
            g.add_edge(7+(leaf-26)//5,leaf)
    else:
        nx.add_path(g,[127]+list(range(27,126)))
    assert nx.is_connected(g) and max(dict(g.degree).values())==6
    assert len(g)==126+t*t and len(g.edges)==131+2*t*t
    assert nx.multi_source_dijkstra_path_length(g,{0,1},cutoff=2).keys()==set(range(27))
    # Two copies of each service. Flag 7 has one extra unary cell.
    cells = [(0,1)] + [e for e in g.edges if set(e)!={0,1}]
    cells = 2*cells + [(7,)]
    assert len(cells)==263+4*t*t
    tr = flags(cells)
    default = {9*i+4*j for i in range(len(cells)) for j in range(3)}
    program = issue(tr,0,default)
    return g,cells,tr,program


def contacted(high,occupied):
    # Fix the outside grid. Its sole possible effect is at vertex 7.
    product00 = F(1)
    for u in range(5):
        factors = []
        for child in range(4):
            special = u==0 and child==0
            lam = F(1,2) if special else F(1)
            leaves = 5-int(special) if high else 0
            vacant = F(2**leaves)
            present = lam if not (occupied and special) else F(0)
            factors.append(vacant/(vacant+present))
        product00 *= 1+prod(factors)
    return product00/(2+product00)


def audit(t,high):
    target,cells,source,program = instance(t,high)
    tr,marker = recover(program)
    assert program.inverted and tr[marker]==source[0] and set(tr)==set(source)
    factors = RotationFactors(tr,marker)
    w,G = active_graph(factors)
    index = {}
    for i,row in enumerate(cells):
        for slot,v in enumerate(row,1):
            a = factors.group[3*i+slot]
            assert index.setdefault(v,a)==a
    assert set(index)==set(target) and len(set(index.values()))==len(index)==len(w)
    for v,j in index.items():
        assert {index[u] for u in target[v]}==G[j]
        assert w[j]==(F(1,2) if v==7 else 1)
    try:
        RoutedLatin(tr,marker)
    except ValueError as error:
        assert "no pendant or twin" in str(error)
    else:
        raise AssertionError("exact pruning already works")
    old = marker_bounds(tr,marker)
    assert old.kind=="00" and old.activity==(1,1) and old.degree==(5,5)
    assert old.refined==(F(13,37),F(16,17))
    new = weighted_bounds(tr,marker)
    h,local = first_certified(tr,marker)
    assert h==8 and new.refined[0]<=local.refined[0]<=local.refined[1]<=new.refined[1]
    n = 38*(2*((3+27*program.m+5)//6))
    thermal = F(1,1<<(7*(2*n+31)))
    coins = [signed_coin(r,program.inverted,n,thermal) for r in (old,new,local)]
    assert coins[2].error<=coins[1].error<F(1,4)
    for outside in (False,True):
        p = contacted(high,outside)
        # The analytic conditional bounds need not lie inside a more
        # precise estimate of the unconditioned rate.
        if high:
            assert p>F(92232,100000)
            assert coins[0].probability()-(1-p)>F(27,100)
        else:
            assert p<F(41755,100000)
    print(t,high,len(cells),len(G),program.m,n,
          "00",*(round(float(x),9) for x in new.refined),
          "XOR",*(round(float(c.probability()),9) for c in coins))
    return target.subgraph(range(27)),coins[0]


if __name__=="__main__":
    print("00 given outside",*(contacted(h,s) for h,s in product((False,True),repeat=2)))
    assert min(contacted(True,s) for s in (0,1))-max(contacted(False,s) for s in (0,1))>F(5047,10000)
    for side in (5,8,17,32):
        (g,a),(h,b) = [audit(side,p) for p in (False,True)]
        assert nx.utils.graphs_equal(g,h) and a==b
