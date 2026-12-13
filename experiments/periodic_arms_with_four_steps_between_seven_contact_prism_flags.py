"""Distance four with equal-size completions. Keep separate low/high witnesses.

All terminal types receive the same lower or the same upper witness.
An even height preserves their order. Round *inward* to certify separation.
"""
from fractions import Fraction as F
from math import prod

import networkx as nx

from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count

S = 10**24
PERIOD = (0,1,1,0,1)
H,A,B,C = range(4)
BOX = ((36939,702214),(66459,771861),(60512,738164),(64955,754956))
INPUT = 65*S//1000,73*S//100


def children(i):
    # i starts at 1 at the children of the two marked roots.
    return ((C,)*6,(H,B,B,B,B),((A if PERIOD[i%5] else B),)*5,(B,)*5)


def parent(*pairs):
    l,h = zip(*pairs)
    z = S**(len(pairs)+1)
    return (-(-z//prod(S+t for t in h)),z//prod(S+t for t in l))


def arms(bounds,depth):
    for i in range(depth,0,-1):
        bounds = tuple(parent(*(bounds[t] for t in row)) for row in children(i))
    return bounds


def ends(x,y):
    return F(S,S+x[1]+y[1]),F(S,S+x[0]+y[0])


def calibration():
    result = arms((INPUT,)*4,20)
    bottom,top = ends(result[H],result[C])
    assert top-bottom>F(50045,100000)
    return bottom,top


def terminal():
    """Attaching to one of the two alternative ports changes no internal edge."""
    g = nx.Graph()
    for j in range(5):
        center = 1+8*j
        g.add_edges_from([(0,center),(center,center+1)])
        g.add_edges_from((center+s,center+t) for s in (1,2) for t in range(3,8))
    return g


def check():
    graph = terminal()
    assert (len(graph),len(graph.edges))==(41,60)
    assert nx.is_connected(graph) and nx.is_bipartite(graph)
    assert min(dict(graph.degree()).values())>=2 and max(dict(graph.degree()).values())<=6
    assert all(graph.degree(v)<6 for v in (0,1))
    z = count(graph)
    lo,hi = (F(z,count(graph,[v]))-1 for v in (0,1))
    assert lo==F(35,68)**5 and hi==F(33,35)/(1+F(35,68)**4)
    boxes = tuple((u*(S//10**6),v*(S//10**6)) for u,v in BOX)
    for (u,v),(a,b) in zip(boxes,arms(boxes,10),strict=True):
        assert lo*S<u<v<hi*S and a<u and v<b
    lower,upper = ends(boxes[H],boxes[C])
    assert upper-lower>F(50055,100000)
    print("terminal",lo,hi,"invariant",lower,upper,float(upper-lower))

    low,high = calibration()
    print("twenty",low,high,float(high-low),"middle",float((high+low)/2))
    pair = (0,S)
    for _ in range(160):
        pair = parent(*([pair]*5))
    six = parent(*([pair]*6))
    for x,y in ((pair,pair),(six,pair),(six,six)):
        l,h = ends(x,y)
        print("regular arms, 160 steps",float(h-l))


if __name__=="__main__":
    check()
