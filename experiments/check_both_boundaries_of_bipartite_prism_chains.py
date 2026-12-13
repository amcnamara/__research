"""Recount terminal masses on received flag edges, including a cut with two uses."""

from fractions import Fraction as F
from math import prod

import networkx as nx

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_the_error_threshold_at_seven_contacts_per_prism_flag import declined
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from two_bipartite_ports_at_a_seven_regular_prism_rotation import (
    checked,couple,parameters,ring,table,unit_contacts)


def masses(g,x,y):
    """Enumerate every subset of one color class and count the opposite side."""
    opened = g.copy()
    opened.remove_edge(x,y)
    left,right = nx.bipartite.sets(g)
    if x in right:
        left,right = right,left
    assert y in right and len(left)<=17
    order = [x]+sorted(left-{x})
    other = {v:i for i,v in enumerate([y]+sorted(right-{y}))}
    masks = [sum(1<<other[v] for v in opened[u]) for u in order]
    values = [0]*4
    for m in range(1<<len(order)):
        used = 0
        for j,mask in enumerate(masks):
            if (m>>j)&1:
                used |= mask
        count = 1<<(len(right)-(used|1).bit_count())
        values[(m&1)*2] += count
        if not used&1:
            values[(m&1)*2+1] += count
    return tuple(values)


def inspect(triples,marker):
    f = RotationFactors(triples,marker)
    g = nx.Graph(f.edges)
    assert checked(g,7,7) and nx.is_bipartite(g) and not nx.has_bridges(g)
    assert len(g)==f.circuits and g.number_of_edges()==len(f.tables)==len(f.edges)
    (x,y),choices = f.tables[f.at]
    assert marker in choices[0,0][0]
    return f,g,x,y


def terminals():
    x = F(0)
    for i in range(1,129):
        x = (65+64*x)/(191+127*x)
        odds,gap = parameters(i)
        assert x==odds and 0<gap<F(1,4**i)
        if i>=3:
            assert F(372,1000)<x<F(373,1000)
        if i<3:
            print("length, exposed, assignments at external neighbors, ratio loss",i,
                  table(i),table(i,external=True),float(gap))
            for inverted in (0,1):
                program = ring(i,bool(inverted))
                rows,marker = recover(program)
                f,g,a,b = inspect(rows,marker)
                opened = masses(g,a,b)
                assert opened==table(i)
                yes = opened[1]+opened[2],opened[0]
                if i==1:
                    assert RoutedLatin(rows,marker).counts()==yes
                else:
                    declined(lambda:RoutedLatin(rows,marker),"pendant or twin")
                print("length, order, contacts, sign, marker masses",i,len(g),len(f.tables),
                      int(program.inverted),yes)
        if i in (3,4,8,16,32,64,128):
            print("length, child odds, uniform relative error",i,float(odds),float(gap))


def mirror():
    for n in (1,2,3,4,6):
        half = nx.path_graph(n)
        for ell in (1,2,3):
            edges = couple(half,0,ell)
            f,g,x,y = inspect(*recover(unit_contacts(edges,inverted=True).program))
            slots = [7-d-int(u==0) for u,d in half.degree]
            total = sum(slots)
            assert len(g)==2*n+14*ell*total
            assert g.number_of_edges()==len(edges)
            # Exact original weights on both halves. Preserve the common scale.
            open_set = [k for k in range(1<<n) if not k&(k>>1)]
            a,b,_,d = table(ell,external=True)
            def single(k):
                used = sum(v for i,v in enumerate(slots) if (k>>i)&1)
                return b**used*a**(total-used)
            one = [sum(single(k) for k in open_set if k&1==j) for j in (0,1)]
            actual = [0]*4
            for k in open_set:
                for j in open_set:
                    value = prod((a,b,b,d)[2*((k>>i)&1)+((j>>i)&1)]**v
                                 for i,v in enumerate(slots))
                    base = F(single(k)*single(j),a**total)
                    assert (1-parameters(ell)[1])**total*base<=value<=base
                    actual[2*(k&1)+(j&1)] += value
            p = F(actual[0],sum(actual[:3]))
            ideal = F(one[0],one[0]+2*one[1])
            assert abs(p-ideal)<=total*parameters(ell)[1]
            print("half, length, chain count, contacts, marker, independent",n,ell,total,
                  len(f.edges),float(p),float(ideal))


if __name__=="__main__":
    terminals()
    mirror()
