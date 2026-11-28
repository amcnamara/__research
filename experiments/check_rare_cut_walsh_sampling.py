"""Compare cut searches, proxy atom masses, exact coins and samples to direct sums."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from check_recovering_signed_five_row_paths import literal_loss,scramble
from check_self_dual_phases_on_two_sided_walsh_expanders import original_rows
from rare_cut_search_for_walsh_phases import minimum_within
from sampling_the_bipartite_hadamard_source import MASK,power_sum,relative_edge
from walsh_sampling_with_a_rare_maximum_cut import (
    BACKGROUND,AlternatingChart,UpperGapHadamardLaw,bad_edges,corrected_partition_bounds,ratio_coin)


def switched_base():
    graph = nx.complete_bipartite_graph(6,6)
    graph.remove_edges_from(((0,6),(1,7)))
    graph.add_edges_from(((0,1),(6,7)))
    return graph


def neighbors(g):
    return tuple(tuple(sorted(g[v])) for v in range(len(g)))


def cut_search():
    rng = Random(5528)
    edges = tuple(combinations(range(5),2))
    instances = []
    for mask in range(1 << len(edges)):
        g = nx.empty_graph(5)
        g.add_edges_from(edge for i,edge in enumerate(edges) if (mask >> i) & 1)
        instances.append(g)
    for n in (7,8,10,12):
        for _ in range(7):
            g = nx.empty_graph(n)
            g.add_edges_from((u,v) for u,v in combinations(range(n),2)
                             if rng.randrange(5) < 1+((u^v) & 1))
            instances.append(g)
    instances.append(switched_base())
    checked = cuts = 0
    for graph in instances:
        n = len(graph)
        edges = list(graph.edges)
        best = min(sum(x[u] == x[v] for u,v in edges)
                   for tail in product((0,1),repeat=n-1) for x in [(0,*tail)])
        for budget in sorted({0,max(0,best-1),best,best+1}):
            found = minimum_within(neighbors(graph),budget)
            assert (found is None) == (budget < best)
            if found:
                d,sides = found
                assert d == best == sum(sides[u] == sides[v] for u,v in edges)
            checked += 1
        for mask in range(1 << (n-1)):
            boundary = [(u,v) for u,v in edges if (mask >> u ^ mask >> v) & 1]
            assert 2*sum(sides[u] != sides[v] for u,v in boundary) >= len(boundary)
            cuts += 1
    return len(instances),checked,cuts


def gas_terms(graph,activity):
    n = len(graph)
    return {s:prod(activity(frozenset(c)) for c in nx.connected_components(graph.subgraph(s)))
            for size in range(n+1) for t in combinations(range(n),size) for s in [frozenset(t)]}


def ratio_and_corrections():
    graph = nx.cycle_graph(5)
    ports = neighbors(graph)
    callbacks = [lambda c,off=off:F(1,((sum(c)+off)%3+1) << (150*len(c))) for off in (0,1)]
    exact = [sum(gas_terms(graph,fn).values()) for fn in callbacks]
    class Digits:
        def __init__(self,value):
            self.val = value
        def randrange(self,stop):
            assert stop == 2
            self.val *= 2
            digit = self.val.numerator//self.val.denominator
            self.val -= digit
            return digit
    checked = brackets = 0
    for prefactor in (F(16,31),F(16,31*64),F(1,3)):
        p = prefactor*exact[0]/exact[1]
        for bits in (19,90,153,200):
            for direction in (-1,1):
                result = ratio_coin(ports,*callbacks,prefactor,Digits(p+direction*F(1,1 << bits)))
                assert result == (direction < 0)
                checked += 1
    class Chart:
        def __init__(self,edges,corr):
            self.neighbors,self.internal,self.corr = ports,edges,corr
        def internal_ratio(self,phase):
            return self.corr
        def activity(self,phase,c):
            return callbacks[0](c)
    weights = gas_terms(graph,callbacks[0])
    for edges in ((),((0,1),),((0,1),(1,2)),((0,1),(1,2),(3,4))):
        for fraction in (F(1,7),F(1,1024)):
            chart = Chart(edges,fraction)
            target = BACKGROUND**len(edges)*sum(
                wt*fraction**sum(u not in s and v not in s for u,v in edges)
                for s,wt in weights.items())
            for b in range(4):
                lo,hi = corrected_partition_bounds(chart,None,b)
                assert lo <= target <= hi
                brackets += 1
    return checked,brackets


def finite_accepted_law():
    """Compare the three actual accepted contributions on entire finite alphabets."""
    graphs = [nx.cycle_graph(5),nx.complete_graph(4),nx.complete_bipartite_graph(2,3)]
    checks = [0,0,0]
    for g in graphs:
        n = len(g)
        d,sides = minimum_within(neighbors(g),len(g.edges))
        inside = [(u,v) for u,v in g.edges if sides[u] == sides[v]]
        crossing = [(u,v) for u,v in g.edges if sides[u] != sides[v]]
        h = min(F(sum((u in s) != (v in s) for u,v in crossing),len(s))
                for size in range(1,n//2+1) for s in combinations(range(n),size))
        labels = (0,1,2,3)  # fixed, paired, paired, never optimal
        dual = (0,2,1,None)
        background = [tuple((dual[l] if x else l) for x in sides) for l in (0,1,2)]
        def factor(a,b):
            if dual[a] == b:
                return F(1)
            return F(1,1 << (12+int(3 in (a,b))))
        atoms = list(product(labels,repeat=n))
        w = {x:prod(factor(x[u],x[v]) for u,v in g.edges) for x in atoms}
        proxy = []
        major = []
        for j,preferred in enumerate(background):
            table,main = {},set()
            for x in atoms:
                defects = {v for v in range(n) if x[v] != preferred[v]}
                if any(2*len(c)>n for c in nx.connected_components(g.subgraph(defects))):
                    continue
                if 2*len(defects)<n:
                    main.add(x)
                untouched = sum(u not in defects and v not in defects for u,v in inside)
                if j:
                    table[x] = w[x]*(BACKGROUND/factor(preferred[0],preferred[0]))**untouched/BACKGROUND**d
                else:
                    table[x] = w[x]
            proxy.append(table)
            major.append(main)
        z = list(map(lambda table:sum(table.values()),proxy))
        D = F(1)
        total = 5*z[0]+D
        for x in atoms:
            bad = sum(dual[x[u]] != x[v] for u,v in g.edges)
            classes = [i for i in range(3) if x in major[i]]
            assert len(classes) <= 1
            if not classes:
                # Unlabeled vertices count their incident bad edges, also for odd orders.
                assert 2*bad >= h*n
            if x in major[0]:
                accepted = (z[0]/total)*(proxy[0][x]/z[0])
                branch = 0
            elif 2*bad >= h*n:
                accepted = (D/total)*F(1,4**n)*(4**n*w[x]/D)
                assert 4**n*w[x]/D <= 1
                branch = 1
            else:
                j, = classes
                p = F(31,32*(1 << (5*d)))
                coin = BACKGROUND**d*z[j]/(2*p*z[0])
                assert coin <= 1
                same = sum(x[u] == background[j][u] and x[v] == background[j][v]
                           for u,v in inside)
                accepted = (4*z[0]/total)*F(1,2)*p*coin*(proxy[j][x]/z[j])
                accepted *= (factor(background[j][0],background[j][0])/BACKGROUND)**same
                branch = 2
            assert accepted == w[x]/total
            checks[branch] += 1
    return tuple(checks)


def singleton_dp(phase):
    first,second = phase
    counts = Counter({(0,0):1})
    for i in range(32):
        a,b = (first >> i) & 1,(second >> i) & 1
        nxt = Counter()
        for (x,y),count in counts.items():
            for bit in (0,1):
                nxt[x+(a^bit),y+(b^bit)] += count
        counts = nxt
    assert sum(counts.values()) == 1 << 32
    return counts


def walsh_components():
    rng = Random(883)
    law = UpperGapHadamardLaw(original_rows(switched_base()))
    k,sides = minimum_within(law.neighbors,2)
    assert k == 2
    chart = AlternatingChart(law,sides)
    checks = single = 0
    original = law.ratio
    law.ratio = chart.ratio = F(1,16)
    for phase in law.alternating[::41]:
        for count in (0,1,3):
            for _ in range(7):
                defects = set(rng.sample(range(law.n),count))
                raw = [phase[i] for i in sides]
                for v in defects:
                    raw[v] ^= 1 << rng.randrange(32)
                w = BACKGROUND**k
                graph = nx.Graph()
                graph.add_nodes_from(range(law.n))
                graph.add_edges_from((u,v) for u,v,_,_ in law.edges)
                for comp in nx.connected_components(graph.subgraph(defects)):
                    vertices = tuple(sorted(comp))
                    w *= chart.component_term(phase,vertices,[raw[v] for v in vertices])
                untouched = sum(not defects.intersection(edge) for edge in chart.internal)
                assert w*chart.internal_ratio(phase)**untouched == law.core_weight(raw)
                checks += 1
        counts = singleton_dp(phase)
        for v in range(law.n):
            inside = sum(sides[v] == sides[u] for u in law.neighbors[v])
            wt = sum(m*relative_edge(law.ratio,4*abs(16-x))**(6-inside)
                     *relative_edge(law.ratio,4*abs(16-y))**inside
                     for (x,y),m in counts.items() if 0<x<32)
            assert chart.activity(phase,frozenset((v,))) == wt/(2*BACKGROUND**inside)
            single += 1
    # An exact trace with positive probability follows the rare k=2 branch.
    class Forced:
        def __init__(self):
            self.geom = iter((0,0,1))
            self.root = 0
        def randrange(self,stop):
            if stop == 32:
                return next(self.geom)
            if stop == 2:
                return 0
            assert stop == law.n
            self.root = (self.root+1)%stop
            return self.root
        def choice(self,items):
            return items[0]
        def getrandbits(self,bits):
            return 0
    law.ratio = F(1,1 << 249)
    raw = law.alternating_attempt(Forced())
    assert law.majority(raw) is None and bad_edges(raw,law.edges) == 2
    assert law.residual_probability(raw) == 0
    law.ratio = original
    return checks,single,len(raw)


def switched_ball_bounds():
    # Degree-six tree sphere test at the spectral threshold; square the comparisons.
    bound_on_endpoint = F(30,(4*32+6)**2)
    assert (F(9,2)-8*bound_on_endpoint)**2 > 20
    for order in (12,40,80,160):
        assert 6*order-8 > F(9,2)*order
    return bound_on_endpoint


def native(decorated):
    source = original_rows(switched_base())
    rng = Random(75961+decorated)
    rows,rename = scramble(source,decorated,rng)
    law = UpperGapHadamardLaw.from_printed(rows)
    named = law.sample_exact(rng)
    old = {v:named[abs(rename(v))] ^ (rename(v)<0) for row in source for v in map(abs,row)}
    loss = literal_loss(rows,named)
    assert loss == literal_loss(source,old) == 3*len(source)//32
    k,_ = minimum_within(law.neighbors,2)
    assert k == 2
    factors,(lo,hi) = law.partition_factors(F(1,1 << 128))
    assert lo == 20 and hi/lo < 1+F(1,1 << 128) and factors[2][1] == 36
    return len(rows),len(named),loss


if __name__ == "__main__":
    print("graphs, budgeted optima, maximum-cut boundary comparisons",*cut_search())
    print("ratio coins and signed count enclosures",*ratio_and_corrections())
    print("accepted self-dual, uniform, and rare phase atoms",*finite_accepted_law())
    print("Walsh components, exact singleton sums, forced two-edge return",*walsh_components())
    print("squared endpoint bound at sphere 32",switched_ball_bounds())
    for decoration in (False,True):
        print("full switched microscopic NAE",decoration,native(decoration))
