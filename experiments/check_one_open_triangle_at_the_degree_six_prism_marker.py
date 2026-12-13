"""Original labelled occurrences, exact residual products and scaled insertion tests."""
from collections import Counter
from fractions import Fraction as F
from math import ceil
from random import Random

import networkx as nx

from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count
from degree_six_counts_from_prism_flags_four_steps_apart import (
    Comb,Probe,estimate as previous,probe)
from one_fixed_singleton_per_triangle_in_the_measured_prism import EffectiveGraph,bitset
from one_open_triangle_at_the_degree_six_prism_marker import (
    Comparison,contacts,estimate,price,separation,signed)
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathSampler


def check(g,r,h,tail):
    graph = contacts(g,r,h,tail)
    total,absent = count(g),count(g,[r])
    truth = total**h,(tail+1)*absent**h
    triangles = 2+tail+h*(g.size()+1)
    assert graph.n==3*triangles
    assert nx.is_connected(nx.Graph([(u,graph.n+i) for i,row in enumerate(graph.pairs)
                                     for u in row+(graph.sources[i],)]))
    for inv in (False,True):
        m = 9*graph.n+(0 if inv else 2)
        split = signed(graph,inv)
        assert split.program.advances(3)
        assert split.lift(bitset(graph.selection(set())))==split.program.default
        assert price(triangles)['variables']==split.program.m*9
        s = PathSampler(graph.triples,m,epsilon=None)
        assert len(s.breaks)==1 and len(s.paths)==3 and s.disabled==0
        assert len(s.orbits)==h*len(g)
        assert max(c.bit_count() for c in s.adj)==max(dict(g.degree).values())
        assert sorted(len(p[1]) for p in s.paths)==sorted((h,tail,tail+2))
        assert tuple(int(x.mass) for x in s.sectors)==truth[::-1 if inv else 1]
        lengths = Counter()
        for row in s.both.rows:
            # Inspect each suffix individually, retaining the actual residual degrees.
            from itertools import product
            for pos in product(*(range(a,b+1) for a,b in row.ranges)):
                blocked = s.blocked(pos)
                assert blocked is not None and not blocked&row.required
                assert (row.free&~blocked)==row.free
                lengths[row.bit^int(inv),pos[2]] += s.residual.partition(row.free)
        assert lengths=={(0,0):truth[0],**{(1,i):absent**h for i in range(tail+1)}}
        for bit in (0,1):
            labels = s.draw(Random(613),bit=bit^inv)
            word = split.lift(bitset(labels))
            assert split.decode(word)==bitset(labels)
            assert ((word>>(split.program.marker-1)&1)^inv)==bit
        try:
            EffectiveGraph(graph.triples,m)
        except ValueError as err:
            assert "self-opposite" in str(err)
        else:
            raise AssertionError("earlier orbit receiver admitted a broken triangle")
        if max(dict(g.degree).values())==6:
            try:
                PathSampler(graph.triples,m)
            except ValueError as err:
                assert "degree-five" in str(err)
            else:
                raise AssertionError("unpriced orbit degree")
    print("flags, vertices, XOR, probability",graph.n,len(g),truth,float(F(truth[1],sum(truth))))
    return F(truth[1],sum(truth))


def calibrate():
    for error in (F(1,4),F(2,5),F(49,100),F(4999,10000),F(1,2)-F(1,1<<32)):
        h,t,margin = separation(error)
        high = (t+1)*F(1000,1065)**h
        low = (t+1)*F(1000,1730)**h
        heat = F(1,1<<(h+217))
        u,v = high/(1+high),low/(1+low)
        assert u>F(1,2)+margin+heat+error and v<F(1,2)-margin-heat-error
        print("error, repeats, tail, guaranteed high, low",error,h,t,float(u),float(v))
    # Independent outward rounding of the final eighty layers.
    for side in (F(283,1000),F(2874,10000)):
        lo,hi = bounds(side,80)
        assert (hi<F(65,1000) if side<F(285,1000) else lo>F(73,100))


def bounds(x,depth):
    scale = 1<<(3*depth+80)
    lo = x.numerator*scale//x.denominator
    hi = lo+1
    z = scale**6
    for _ in range(depth):
        lo,hi = z//(scale+hi)**5,-(-z//(scale+lo)**5)
    return F(lo,scale),F(hi,scale)


def power_price():
    g = nx.cycle_graph(3)
    p = Probe(g,0,Comb(()),1)
    plan = Comparison(p,2,3)
    large,root = plan.signal()
    assert count(large)==26**5+20**5
    u = F(count(large,[root]),count(large))
    assert u==1/(1+(1+F(2,5)*F(3,4))**-5)
    assert plan.program(True).m*9==plan.inventory()['variables']
    assert check(large,root,2,3)==4*u*u/(1+4*u*u)
    p = probe(g,0,F(3,4),F(1,128))
    plan = Comparison(p,5,4)
    print("full, old vertices and edges, new per-copy vertices and edges",p.size(),plan.size())
    print("triangles and registered inventory",plan.triangles(),plan.inventory())


def insertion(g,eps,delta,seed):
    rng = Random(seed)
    exact = count(g)
    tau = eps/(400*len(g))
    calls=Counter()
    seen = {}
    hard = Counter()

    def answer(job,trials):
        new = isinstance(job,Comparison)
        base = job.base if new else job
        old = base.graph
        key = len(old),tuple(sorted(old.edges())),base.root
        if key not in seen:
            seen[key] = F(count(old,[base.root]),count(old))
        x = base.field.ratio*seen[key]
        l,u = bounds(x,base.amplifier)
        choice = int(rng.choice((True,False)))
        if u<=F(65,1000):
            choice = 1
        elif l>=F(73,100):
            choice = 0
        else:
            calls['gray',new]+=1
        calls['calls',new]+=1
        calls['trials',new]+=trials
        if new:
            hard['largest'] = max(hard['largest'],job.inventory()['pivots'])
        return choice*trials

    for new,solver in ((True,estimate),(False,previous)):
        z = solver(g,eps,delta,answer)
        assert abs(z-exact)<eps*exact
        print("new, vertices, count, estimate, screens, gray, draws",new,len(g),exact,float(z),
              calls['calls',new],calls['gray',new],calls['trials',new],flush=True)
    assert calls['calls',True]==calls['calls',False]
    assert calls['trials',True]*625==calls['trials',False]
    assert calls['calls',True]<=6*len(g)*ceil(1/tau).bit_length()
    print("peak registered pivot bits",hard['largest'].bit_length())


if __name__=="__main__":
    calibrate()
    high = check(nx.windmill_graph(3,3),0,5,4)
    g = nx.disjoint_union(nx.windmill_graph(2,3),nx.windmill_graph(2,3))
    g.add_edges_from([(10,0),(10,5)])
    low = check(g,10,5,4)
    assert high-low>F(3,5)
    power_price()
    for source in (nx.complete_graph(7),nx.complete_bipartite_graph(6,6),
                   nx.disjoint_union(nx.complete_graph(7),nx.complete_graph(7))):
        insertion(source,F(1,5),F(1,10),915)
