"""Reconstruct every candidate from labelled triples and check the oracle schedule."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

import networkx as nx

from a_passive_star_at_a_six_contact_prism_marker import Passive,contacts,estimate,signed
from check_arm_layers_and_root_comparisons_on_weighted_prism_graphs import count
from check_one_open_triangle_at_the_degree_six_prism_marker import bounds
from degree_six_counts_from_prism_flags_four_steps_apart import Comb, Probe, probe
from one_fixed_singleton_per_triangle_in_the_measured_prism import bitset
from one_inactive_distribution_at_five_closed_prism_contacts import FiveContacts
from one_open_triangle_at_the_degree_six_prism_marker import estimate as earlier,price
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathSampler


def check(g,r,leaves=6,repeats=5,tail=4):
    h = contacts(g,r,leaves=leaves,repeats=repeats,tail=tail)
    z,d = count(g),count(g,[r])
    unit = 2**leaves*d**repeats
    a,b,c = (tail+1)*unit,2**leaves*z**repeats,z**repeats
    t = 3+tail+2*leaves+repeats*(g.size()+1)
    assert h.n==3*t and len(h.triples)==54*t
    assert nx.is_connected(nx.Graph([(u,h.n+i) for i,row in enumerate(h.pairs)
                                     for u in row+(h.sources[i],)]))
    for inv in (False,True):
        m = 9*(h.n+3)+int(not inv)
        split = signed(h,inv)
        assert split.program.advances(3) and price(t)['variables']==9*split.program.m
        assert split.lift(bitset(h.selection(set())))==split.program.default
        s = PathSampler(h.triples,m,epsilon=None)
        assert len(s.breaks)==1 and len(s.paths)==3 and not s.disabled
        assert len(s.orbits)==1+leaves+repeats*len(g)
        assert max(w.bit_count() for w in s.adj)==max(leaves,max(len(g[v]) for v in g))
        assert [len(p) for _,p,_ in s.paths]==[1+repeats,tail+2,tail]
        i,kind = s.data.mark
        assert i in s.fixed and kind==inv
        x,other = sorted(s.data.require[i],key=lambda u:u in s.owner)
        center = s.owner[other]
        assert x==s.paths[0][1][0] and len(s.orbits[center])==1+2*leaves
        assert len(s.delete)==1+repeats and s.delete[0,center]==1+repeats
        assert s.adj[center].bit_count()==leaves
        for j in range(len(s.orbits)):
            if s.adj[center]>>j&1:
                assert len(s.orbits[j])==2 and s.adj[j]==1<<center
        assert tuple(int(sec.mass) for sec in s.sectors)==(b,a+c)[::-1 if inv else 1]
        weights = Counter()
        for row in s.both.rows:
            for pos in product(*(range(l,u+1) for l,u in row.ranges)):
                on = bool(row.active)
                occupied = row.required>>center&1
                assert not row.free>>center&1 and not (on and occupied)
                assert row.bit^inv==(on or occupied)
                assert pos[:2]==((1+repeats)*on,0) and (on or not pos[2])
                weights[on,occupied,pos[2]] += s.residual.partition(row.free)
        assert weights=={(False,0,0):b,(False,1,0):c,
                         **{(True,0,i):unit for i in range(tail+1)}}
        for bit in (0,1):
            labels = bitset(s.draw(Random(109),bit=bit^inv))
            word = split.lift(labels)
            assert split.decode(word)==labels
            assert (word>>(split.program.marker-1)&1)^inv==bit
        if repeats==5:
            try:
                FiveContacts(h.triples,m)
            except ValueError as e:
                assert "five contacts" in str(e)
            else:
                raise AssertionError("five-contact reader accepted the extra deletion")
        else:
            coin = FiveContacts(h.triples,m)
            lo,hi = coin.absence
            assert lo<=F(b,a+b+c)<=hi
            lo,hi = coin.interval
            assert lo<=F(b if inv else a+c,a+b+c)<=hi
    print("triples, A,B,C, physical XOR one",len(h.triples),a,b,c,float(F(a+c,a+b+c)))
    return F(a+c,a+b+c)


def insertion(g):
    tau = F(1,2000*len(g))
    seen = {}
    costs = []
    for solver in (earlier,estimate):
        rng = Random(915)
        stats = Counter()

        def answer(job,trials):
            new = isinstance(job,Passive)
            assert new==(solver is estimate)
            base = job.base
            old = base.graph
            key = len(old),tuple(sorted(old.edges())),base.root
            if key not in seen:
                seen[key] = F(count(old,[base.root]),count(old))
            l,u = bounds(base.field.ratio*seen[key],base.amplifier)
            choice = rng.choice((True,False))
            if u<=F(65,1000):
                choice = True
            elif l>=F(73,100):
                choice = False
            else:
                stats['gray']+=1
            stats['draws']+=trials
            stats['screens']+=1
            stats['bits'] = max(stats['bits'],job.inventory()['pivots'].bit_length())
            if not new:
                return choice*trials
            assert job.triangles()==24+5*job.size()[1]
            # Nearest integral replies strictly beyond the two safety margins.
            return (535*trials//1000+1) if choice else (505*trials-1)//1000

        z = solver(g,F(1,5),F(1,10),answer)
        actual = count(g)
        assert abs(z-actual)<F(actual,5)
        assert stats['screens']<=6*len(g)*((1/tau).numerator.bit_length())
        costs.append((z,stats))
    (z,old),(w,new) = costs
    assert z==w and old['screens']==new['screens'] and old['gray']==new['gray']
    assert old['draws']<=9*new['draws']<=old['draws']+8*new['screens']
    print("vertices, count, estimate, old charges, new charges",len(g),actual,float(z),old,new)


def calibration():
    def vacant(r):
        return 1/(1+F(1,64)+5/(1+r)**5)
    l,u = vacant(F(65,1000)),vacant(F(73,100))
    assert 1-l-F(1,4)-F(1,4096)>F(535,1000)
    assert 1-u+F(1,4)+F(1,4096)<F(505,1000)
    print("joint vacancy extremes, gap",float(l),float(u),float(u-l))
    # Expand a small level through the full service adapter and price a real probe.
    g = nx.cycle_graph(3)
    demo = Passive(Probe(g,0,Comb(()),0),5,4)
    for inv in (True,False):
        assert demo.program(inv).m*9==demo.inventory()['variables']
    actual = Passive(probe(g,0,F(3,4),F(1,128)),5,4)
    print("calibrated depth, signal, triangles, inventory",actual.base.amplifier,
          actual.size(),actual.triangles(),actual.inventory())


if __name__=="__main__":
    calibration()
    parallel = nx.MultiGraph([(0,1),(0,1)])
    assert check(parallel,0,1,1,2)==F(15,21)
    check(parallel,0)
    check(nx.cycle_graph(3),0)
    high = check(nx.windmill_graph(3,3),0)
    g = nx.disjoint_union(nx.windmill_graph(2,3),nx.windmill_graph(2,3))
    g.add_edges_from([(10,0),(10,5)])
    assert high-check(g,10)>F(1,2)
    for g in (nx.complete_graph(7),nx.complete_bipartite_graph(6,6),
              nx.disjoint_union(nx.complete_graph(7),nx.complete_graph(7))):
        insertion(g)
