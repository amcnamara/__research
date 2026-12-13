"""Check degree-seven root arithmetic, exact finite contacts and noisy comparison margins."""

from fractions import Fraction as F
from itertools import product
from math import prod

import networkx as nx

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_the_two_degree_seven_prism_taps_on_measured_bundles import joined
from reading_bipartite_counts_at_one_both_absent_rotation import BipartiteRotation
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from seven_or_eight_matched_layers_at_a_prism_edge import edge_interval
from unit_degree_seven_at_a_both_absent_prism_rotation import (
    Comparison,checked,compare,estimate,source,tune)


def exact(h,root):
    """Independent check by biconnected blocks, evaluated at articulation bits."""
    blocks = list(nx.biconnected_components(h))
    inc = nx.Graph((u,~i) for i,vs in enumerate(blocks) for u in vs)
    assert nx.is_tree(inc)
    below = dict(nx.bfs_successors(inc,root))
    data = {}
    for x in reversed(list(nx.bfs_tree(inc,root))):
        if x>=0:
            data[x] = tuple(prod(data[y][b] for y in below.get(x,())) for b in (0,1))
        else:
            vertices = blocks[~x]
            other = below[x]
            v, = vertices.difference(other)
            assert len(vertices)<=12
            edges = tuple(h.subgraph(vertices).edges)
            options = [0,0]
            for bits in product((0,1),repeat=len(vertices)):
                pins = dict(zip([v]+other,bits,strict=True))
                if any(pins[i] and pins[j] for i,j in edges):
                    continue
                options[pins[v]] += prod(data[i][pins[i]] for i in other)
            data[x] = tuple(options)
    return data[root]


def vacancy(h,root):
    a,b = exact(h,root)
    return F(a,a+b)


def whole(g):
    z = 1
    for subset in nx.connected_components(g):
        z *= 2 if len(subset)==1 else sum(exact(g.subgraph(subset),min(subset)))
    return z


def certified(x,levels,b=6):
    """Outward round the actual finite copied recurrence at every level."""
    d = 1<<144
    lo,hi = int(x*d),-int(-x*d//1)
    assert F(lo,d)<=x<=F(hi,d)
    for _ in range(levels):
        lo,hi = d**(b+1)//(d+hi)**b,-((-d**(b+1))//(d+lo)**b)
    return F(d,d+2*hi),F(d,d+2*lo)


def arith():
    assert 6/(1+F(258,1000))**7>F(6,5)
    assert F(6,5)**10>6
    for x in (F(253,1000),F(258,1000)):
        a,b = certified(x,30)
        assert (a>F(16,17)) if x<F(255,1000) else (b<F(5,13))
    for b in (5,6):
        # Both terminal graphs are simple and bipartite. Each side uses
        # a K(2,6) rooted on its size two or its size six part.
        for depth in (8,20,100):
            p,_ = certified(F(2,65),depth,b)
            _,q = certified(F(32,35),depth,b)
            assert (p-q>F(1,2))==(b==6)
            print("children, depth, certified separation",b,depth,round(float(p-q),10))
    assert F(16,17)-F(1,4)-F(1,1024)>F(2,3)+F(1,48)
    assert F(5,13)+F(1,4)+F(1,1024)<F(2,3)-F(1,48)
    for j in range(101):
        target = F(1,9)+F(7*j,900)
        c = tune(target,F(1,10000))
        g = nx.Graph()
        root = c.add(g)
        a,b = exact(g,root)
        assert F(b,a)==c.ratio
    print("terminal combs",101)


def literal():
    regular,totals = joined(False,False)
    m = BipartiteRotation(*recover(regular))
    interval = edge_interval(m.graph,set(m.ports),8)
    assert interval[0]<=F(totals[0],sum(totals))<=interval[1]
    assert interval[1]-interval[0]<F(1,2)
    print("earlier degree-six interval",*interval)
    for graph in (nx.cycle_graph(4),nx.cycle_graph(6),nx.complete_graph(7)):
        s = source(graph,0,F(1,20))
        control = compare(s,F(3,4),F(1,16))
        one = Comparison(s,control.comb,1)
        edges = one.contacts()
        g = nx.Graph(edges)
        assert nx.is_bipartite(graph)==nx.is_bipartite(g)
        assert checked(g,2,7) and len(edges)==g.number_of_edges()
        u,v = edges[0]
        g.remove_edge(u,v)
        a,b = exact(g.subgraph(nx.node_connected_component(g,u)),u)
        expected = 2*a*b,a*a
        assert F(b,a)==(1+control.comb.ratio*vacancy(graph,0))**-6
        for sign in (0,1):
            p = one.program(inverted=bool(sign))
            rows,marker = recover(p)
            model = RotationFactors(rows,marker)
            seen = nx.Graph(model.edges)
            assert len(model.edges)==seen.number_of_edges()==len(edges)
            assert len(seen)==one.size()[0] and checked(seen,2,7)
            assert p.inverted==sign and model.marker in model.tables[model.at][1][0,0][0]
            if len(graph)!=6:
                # K7 and C4 reduce by twins; C6 is the obstruction.
                assert RoutedLatin(rows,marker).counts()==expected
            else:
                try:
                    RoutedLatin(rows,marker)
                except ValueError as exc:
                    assert "no pendant or twin" in str(exc)
                else:
                    raise AssertionError("C6 unexpectedly pruned")
        print("one explicit level, original, order, cells, mass bits",
              len(graph),*one.size(),*(z.bit_length() for z in expected),flush=True)


def count_tests():
    work = []
    sources = []
    def make_oracle(direction):
        cache = {}
        def query(job,trials):
            s = job.source
            tag = id(s)
            if tag not in cache:
                sources.append(s)
                assert checked(s.graph,2,7) and s.graph.degree(s.root)<=6
                cache[tag] = vacancy(s.graph,s.root)
            x = cache[tag]*job.comb.ratio
            a,b = certified(x,job.levels)
            assert b-a<F(1,1<<24)
            work.append((job.levels,job.size()[1]))
            # Use synthetic percentages with each direction of the allowed
            # oracle and thermal bias, rounded inward to the integer grid.
            if direction==1:
                return min(trials,int(trials*(b+F(1,4)+F(1,1024))))
            return max(0,-int((-trials*(a-F(1,4)-F(1,1024)))//1))
        return query

    for n in (0,1,2):
        h = nx.complete_graph(n)
        assert estimate(h,F(1,4),F(1,4),None)==n+1
    for p in range(1,7):
        h = nx.star_graph(p)
        if p<6:
            h.add_edges_from([(0,p+1),(p+1,p+2),(p+2,p+3),(p+3,p+1)])
        s = source(h,0,F(1,16))
        assert s.conditional is not None
        assert abs(s.decode(vacancy(s.graph,s.root))-vacancy(h,0))<F(1,256)
        assert nx.is_bipartite(h)==nx.is_bipartite(s.graph)
    graphs = [nx.star_graph(6),nx.cycle_graph(6),nx.complete_graph(7),
              nx.complete_bipartite_graph(6,6),nx.wheel_graph(7),
              nx.disjoint_union(nx.path_graph(5),nx.empty_graph(3))]
    for g in graphs:
        z = whole(g)
        for sign in (0,1):
            ans = estimate(g,F(1,20),F(1,100),make_oracle(sign))
            assert abs(ans/z-1)<=F(1,20)
        print("checked source, vertices, exact",g.number_of_edges(),len(g),z,flush=True)
    print("graphs with leaves, sources, thresholds, maximum levels, cells at that level",
          6,len(sources),len(work),*max(work),flush=True)


if __name__=="__main__":
    arith()
    literal()
    count_tests()
