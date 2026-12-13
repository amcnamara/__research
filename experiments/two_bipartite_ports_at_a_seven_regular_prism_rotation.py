"""Two opposite missing incidences on bipartite degree-seven flag graphs."""

from fractions import Fraction as F

import networkx as nx

from unit_degree_seven_at_a_both_absent_prism_rotation import checked
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


BOND = (1,1,1,0)
CELL = (127,64,64,1)


def product(left,right):
    """Row-major order 00,01,10,11. Sum over the contracted terminal."""
    a,b,c,d = left
    e,f,g,h = right
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)


def table(length,*,external=False):
    if not isinstance(length,int) or length<1:
        raise ValueError("one or more cells required")
    t = CELL
    for _ in range(1,length):
        t = product(product(t,BOND),CELL)
    return product(product(BOND,t),BOND) if external else t


def parameters(length):
    a,b,c,d = table(length,external=True)
    # Exact relative correction for simultaneous occupation of the two
    # external neighbors. The three other entries factor identically.
    assert b==c and b*c-a*d==3969**length and b>=191**length
    return F(a-b,b),F(b*c-a*d,b*c)


def extend(g,length):
    """Fresh chain. Its two exposed vertices have degree six."""
    if length<1:
        raise ValueError("empty chain")
    first = len(g)
    for i in range(length):
        v = len(g)
        g.add_edges_from((v+j,v+7+k) for j in range(7) for k in range(7) if j or k)
        if i:
            g.add_edge(v-7,v)
    return first,v+7


def close_contacts(g,x,y):
    if x==y or g.has_edge(x,y):
        raise ValueError("not a new marked edge")
    edges = ((x,y),*g.edges)
    g.add_edge(x,y)
    if not (nx.is_bipartite(g) and checked(g,7,7) and len(edges)==g.number_of_edges()):
        raise ValueError("failed the bipartite regular control")
    return edges


def ring(length,inverted=True):
    g = nx.Graph()
    x,y = extend(g,length)
    return unit_contacts(close_contacts(g,x,y),inverted=inverted).program


def couple(half,root,length):
    """Connect each vacancy to the reflected vacancy with its own chain.

    A caller reserves one missing slot of root for the final marked edge.
    All remaining sites may have several missing slots.
    """
    if (half.is_directed() or half.is_multigraph() or not len(half)
            or set(half)!=set(range(len(half))) or root not in half
            or not nx.is_connected(half) or not nx.is_bipartite(half)
            or any(d+(u==root)>7 for u,d in half.degree)):
        raise ValueError("invalid half before reflection")
    n = len(half)
    g = nx.empty_graph(2*n)
    for u,v in half.edges:
        g.add_edges_from(((u,v),(u+n,v+n)))
    for u,d in half.degree:
        for _ in range(7-d-(u==root)):
            a,b = extend(g,length)
            g.add_edges_from(((u,a),(b,u+n)))
    return close_contacts(g,root,root+n)
