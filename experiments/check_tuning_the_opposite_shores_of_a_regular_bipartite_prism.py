"""Count paired states on small graphs, then enclose the large calibration."""

from fractions import Fraction as F
from functools import cache
from math import ceil,prod

import networkx as nx

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_both_boundaries_of_bipartite_prism_chains import inspect
from check_regular_slot_prices_at_a_single_prism_rotation import sets
from check_unit_degree_seven_at_a_both_absent_prism_rotation import certified
from measuring_one_silent_contact_in_a_regular_bipartite_prism import (
    ACTIVITY,LEFT,RIGHT,Arm,Query,add_limb,estimate,plan,probe)
from two_bipartite_ports_at_a_seven_regular_prism_rotation import (
    BOND,parameters,product,table)
from unit_degree_seven_at_a_both_absent_prism_rotation import center


def inside(graph):
    return sets(tuple(sum(1<<u for u in graph[v]) for v in range(len(graph))))


def field_check():
    assert ACTIVITY>F(5**5,4**6)
    for j in range(1,7):
        assert (1+RIGHT)**-j<ACTIVITY<(1+LEFT)**-j
    # Bound the rounded high/low terminal odds starting anywhere in the
    # chain interval, using an outward grid and charging each floor error.
    scale = 10**11
    x,y = F(372,1000),F(373,1000)
    for step in range(1,10):
        x,y = F(scale//(1+y)**6,scale)-F(1,1<<38),F(ceil(scale/(1+x)**6),scale)
        if step==8:
            assert F(727,1000)<x<y<F(731,1000)
            print("high",float(x),float(y))
    assert F(37,1000)<x<y<F(38,1000)
    print("low",float(x),float(y))
    h,l = F(731,1000),F(37,1000)
    assert (1+h)/(1+l)<(1+RIGHT)/(1+LEFT)
    assert (1+F(727,1000))**-5/(1+RIGHT)<LEFT
    assert (1+F(38,1000))**-5/(1+LEFT)>RIGHT
    assert (1+l)**-5<F(21,25)
    for depth in range(6):
        g = nx.empty_graph(1)
        add_limb(g,0,depth)
        assert nx.is_tree(g) and len(g)==1+(6**depth-1)//5
        assert sum(7-d for _,d in g.degree)-6==6**depth
    for i in (3,4,6,12):
        for digits in ((),(0,),(5,),(1,0,2,4,5,3),(1,2)*15):
            a = Arm(i,digits)
            lo,hi = a.enclosure()
            assert lo<=a.odds()<=hi
            assert 5*a.order()+1==a.slots()
    count = 0
    for n in (1,2,12,1000):
        p = plan(n,F(1,20),F(1,200))
        for k in range(1,7):
            a = p.source_arm(k)
            lo,hi = a.enclosure()
            assert ACTIVITY-k*p.tolerance<(1+hi)**-k<=(1+lo)**-k<ACTIVITY+k*p.tolerance
            count += 1
        for i in range(33):
            z = F(32+i,64)
            a = p.gain(z)
            lo,hi = a.enclosure()
            x = center(p.tau/1024)/z
            assert x-p.tau/16<(1+hi)**-5<=(1+lo)**-5<x+p.tau/16
            count += 1
    print("power and gain checks",count,flush=True)


def joined(t):
    return product(product(BOND,t),BOND)


def actual(s,length,depth):
    # Evaluate both endpoints of each actual contact graph at the flag level.
    w = table(length,external=True)
    vs = list(s.sites())
    m = [0]*4
    masks = inside(s.graph)
    for j in masks:
        for k in masks:
            m[2*(j&1)+(k&1)] += prod(
                w[2*((j>>v)&1)+((k>>v)&1)]**d for v,d,_ in vs)
    m = [u*v**5 for u,v in zip(joined(m),w)]
    for _ in range(depth):
        m = [v**6 for v in joined(m)]
    return F(m[0],sum(m[:3]))


def footprint():
    # Use empty paths to expose the physical paired term without calibrated
    # side trees. Each terminal remains a genuine chain.
    for h,k in ((nx.path_graph(2),0),(nx.complete_bipartite_graph(3,3),1)):
        for length in (1,3):
            for depth in ((0,1) if length==1 else (0,)):
                a = Arm(length,())
                s = probe(h,k,(None,)+(a,)*6)
                q = Query(s,a,depth)
                chains,order,contacts = q.size()
                edges = q.contacts()
                assert len(nx.Graph(edges))==order and len(edges)==contacts
                for sign in (False,True):
                    program = q.program(sign)
                    f,g,x,y = inspect(*recover(program))
                    assert (len(g),len(f.edges),program.inverted)==(order,contacts,sign)
                p = actual(s,length,depth)
                x,e = parameters(length)
                scale = 1/(1+x)
                z = [sum(scale**sum(n for u,n,_ in s.sites() if (m>>u)&1)
                         for m in inside(s.graph) if m&1==j) for j in (0,1)]
                y = scale**5*z[0]/sum(z)
                for _ in range(depth):
                    y = (1+y)**-6
                r = 1/(1+2*y)
                assert p!=r and abs(p-r)<=chains*e
                print("component, length, depth, chains, contacts, coupled, split",
                      len(h),length,depth,chains,contacts,float(p),float(r),flush=True)


@cache
def vacancy(s):
    # Directed interval on the virtual source before six-way copying.
    scale = 1<<90
    caps = {}
    for v,d,a in s.sites():
        lo,hi = a.enclosure()
        caps[v] = (scale//(1+hi)**d,ceil(scale/(1+lo)**d))
    m = [[0,0],[0,0]]
    for mask in inside(s.graph):
        for k in (0,1):
            m[mask&1][k] += prod(c[k] if mask&(1<<v) else scale for v,c in caps.items())
    (a,b),(c,d) = m
    return F(a,a+d),F(b,b+c)


def exercise():
    sources = [nx.empty_graph(3),nx.path_graph(2),nx.star_graph(6),nx.cycle_graph(6),
               nx.complete_bipartite_graph(6,6),nx.disjoint_union(nx.path_graph(3),nx.cycle_graph(4))]
    calls = 0
    largest = 0
    for g in sources:
        actual_z = sum(ACTIVITY**mask.bit_count() for mask in inside(g))
        for slack in (None,F(1,256)):
            cfg = plan(len(g),F(1,20),F(1,100),slack)
            for upward in (False,True):
                def ask(job,n):
                    nonlocal calls,largest
                    calls += 1
                    chains,order,cells = job.size()
                    largest = max(largest,cells)
                    assert n==cfg.trials and 7*order==2*cells and chains<=cfg.limit
                    u,v = vacancy(job.source)
                    x,y = job.arm.enclosure()
                    assert job.levels%2==0
                    lo = certified(v/(1+x)**5,job.levels)[0]
                    hi = certified(u/(1+y)**5,job.levels)[1]
                    assert 0<lo<=hi<1 and hi-lo<F(1,1<<64)
                    heat = F(1,1<<100)
                    pairing = 12*chains*F(1,4**cfg.length)
                    assert pairing<cfg.allowance/256
                    bias = F(1,4) if slack is None else F("0.2953374448633902")-slack
                    return (min(n,int((lo+bias+heat+pairing)*n)) if upward else
                            max(0,ceil((hi-bias-heat-pairing)*n)))
                got = estimate(g,F(1,20),F(1,100),ask,slack=slack)
                assert abs(got/actual_z-1)<F(1,20)
                print("order, edges, levels, length, direction, actual, estimate",
                      len(g),g.number_of_edges(),cfg.depth,cfg.length,int(upward),
                      round(float(actual_z),8),round(float(got),8),flush=True)
    print("synthetic comparisons and largest priced contact graph",calls,largest)
    for bad in [nx.star_graph(7),nx.cycle_graph(5),nx.MultiGraph([(0,1)]),nx.path_graph(2).to_directed()]:
        try:
            estimate(bad,F(1,20),F(1,10),None)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a bad source")


if __name__=="__main__":
    field_check()
    footprint()
    exercise()
