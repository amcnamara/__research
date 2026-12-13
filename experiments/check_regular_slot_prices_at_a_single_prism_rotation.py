"""Edge tables from literal seven-regular graphs and independent cut-vertex counts."""

from fractions import Fraction as F
from functools import cache
from math import ceil,prod

import networkx as nx

from check_a_both_absent_marker_after_the_exact_prism_pruning_stops import recover
from check_a_marked_pair_on_two_numbered_seven_regular_prisms import example
from check_unit_degree_seven_at_a_both_absent_prism_rotation import certified
from pricing_a_single_silent_rotation_on_seven_regular_conflicts import (
    MID,HIGH,LOW,R,S,H,L,I,J,SIDES,Arm,Query,checked,estimate,gain,probe,
    ratio,restore,schedule,tune)
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from the_error_threshold_at_seven_contacts_per_prism_flag import precision
from unit_degree_seven_at_a_both_absent_prism_rotation import Source,center,compare


@cache
def sets(neighbors):
    # Independent sets, encoded by a bitset, in one biconnected block.
    masks = [0]
    for i,nb in enumerate(neighbors):
        masks.extend([s|(1<<i) for s in masks if not s&nb])
    return tuple(masks)


def counts(g,root):
    """No generator labels. Eliminate each actual block below its articulation."""
    blocks = list(nx.biconnected_components(g))
    inc = nx.Graph()
    for i,vertices in enumerate(blocks):
        inc.add_edges_from((~i,v) for v in vertices)
    assert nx.is_tree(inc)
    children = dict(nx.bfs_successors(inc,root))
    out = {}
    for x in reversed(list(nx.bfs_tree(inc,root))):
        if x>=0:
            out[x] = tuple(prod(out[j][bit] for j in children.get(x,())) for bit in (0,1))
            continue
        block = blocks[~x]
        y, = block.difference(children[x])
        order = [y]+children[x]
        assert len(order)<=15
        nb = tuple(sum(1<<j for j,v in enumerate(order) if v in g[u]) for u in order)
        result = [0,0]
        for mask in sets(nb):
            result[mask&1] += prod(out[v][(mask>>i)&1] for i,v in enumerate(order) if i)
        out[x] = tuple(result)
    return out[root]


def vacancy(s):
    off,on = counts(s.graph,s.root)
    return F(off,off+on)


def mass_table(g,x,y):
    # All deficits except the edge under consideration already cost a factor R.
    order = [x,y]+[v for v in g if v not in (x,y)]
    nb = [sum(1<<j for j,v in enumerate(order) if v in g[u]) for u in order]
    nb[0] ^= 2
    nb[1] ^= 1
    out = [0]*4
    powers = [7-g.degree(i) for i in order]
    for mask in sets(tuple(nb)):
        k = sum(p for i,p in enumerate(powers) if (mask>>i)&1)
        out[mask&3] += R**k
    return out


def ports():
    for g,t in ((MID,F(1,4)),(LOW,L),(HIGH,H)):
        assert checked(g,6,7) and all(d==7-(i==0) for i,d in g.degree())
        a,b = counts(g,0)
        assert F(b,a)==t
        print("port order, vacant and occupied",len(g),a,b,flush=True)
    assert SIDES[5]/(1+J)<I<J<SIDES[0]/(1+I)
    for a,b in zip(SIDES,SIDES[1:]):
        assert a/(1+J)<b/(1+I) and a>b
    assert 1/(1+I)**2<F(4,5) and 1-S/R>F(1,9)
    assert (1+J)**-5<F(255,1000)<F(512,1000)<(1+I)**-5
    for k in range(129):
        target = I+(J-I)*k/128
        c = tune(target,F(1,1<<20))
        assert abs(c.odds()-target)<=F(1,1<<20)
        z = F(1,2)+F(k,256)
        a = gain(z,F(1,4096))
        assert abs((1+a.odds())**-5-center(F(1,1<<30))/z)<F(1,16*4096)
    # One short reversed path with all side multiplicities.
    arm = Arm((5,1,3,0,2,4))
    g = nx.Graph()
    point = arm.attach(g)
    a,b = counts(g,point)
    assert len(g)==arm.size() and F(b,a)==arm.odds()
    assert all(d==7-(u==point) for u,d in g.degree())
    print("tuned ratios, gains, explicit arm order",129,129,len(g),flush=True)


def exposed():
    total = disconnected = 0
    for g in (nx.complete_graph(8),example(False),example(True)):
        h = g.copy()
        exact = sum(counts(h,0))
        product = (1+R**7)**len(g)
        for x,y in g.edges:
            a,b,c,d = mass_table(h,x,y)
            z = a+R*(b+c)+R**2*d
            p,q,w = (restore(vacancy(probe(h,u,v,tilt))) for u,v,tilt in (
                (x,y,False),(y,x,False),(x,y,True)))
            assert p*z==a+R*c and q*z==a+R*b
            assert w*(a+R*b+S*c+R*S*d)==a+S*c
            step = ratio(p,q,w)
            assert step*z==a+b+c and F(1,4)<=step<=F(5,4)
            product *= step
            h.remove_edge(x,y)
            if not nx.has_path(h,x,y):
                disconnected += 1
                assert p==w
            total += 1
        assert product==exact
        print("edge deletion, input order, count",len(g),exact,flush=True)
    print("cut tables, punctured graphs, separated endpoints",total,3*total,disconnected)


def naive():
    # Use the original threshold comb at the actual K7,7 vacancy.
    # Cap every unused contact by MID with the probe and parent reserved.
    s = probe(example(False),0,7,False)
    q = vacancy(s)
    tau,z = F(1,50),F(7,10)
    job = compare(Source(s.graph,s.root,None),z,tau)
    graph = nx.Graph()
    root = job.comb.add(graph)
    from pricing_a_single_silent_rotation_on_seven_regular_conflicts import attach
    for u,d in list(graph.degree()):
        for _ in range(7-d-2*(u==root)):
            graph.add_edge(u,attach(graph,MID))
    a,b = counts(graph,root)
    weak = F(b,a)
    good = (1+gain(z,tau).odds())**-5
    assert q==F(11,15) and q>z+tau
    assert q*job.comb.ratio>F(258,1000) and q*good>F(258,1000)
    assert q*weak<F(253,1000)
    print("old, uniformly filled, newly tuned ratios times probe",
          *(round(float(q*v),10) for v in (job.comb.ratio,weak,good)),flush=True)


def literal():
    tau = F(1,50)
    z = F(39,50)
    depth,_,_ = schedule(tau,1,None)
    assert abs(R**5-center(F(1,1<<32))/z)<tau/16
    for d in (0,1,2):
        for inverted in (False,True):
            old = None
            for cliques in (False,True):
                g = example(cliques)
                s = probe(g,0,7,False)
                q = vacancy(s)
                assert q==(F(81,94) if cliques else F(11,15))
                assert abs(q-z)>tau
                j = Query(s,Arm(()),d)
                pairs = j.contacts()
                raw = nx.Graph(pairs)
                assert checked(raw,7,7) and len(pairs)==raw.number_of_edges()
                u,v = pairs[0]
                raw.remove_edge(u,v)
                piece = raw.subgraph(nx.node_connected_component(raw,u))
                a,b = counts(piece,u)
                p = F(a,a+2*b)
                lo,hi = certified(q*R**5,d)
                assert lo<=p<=hi
                state = j.program(inverted)
                rows,marker = recover(state)
                model = RotationFactors(rows,marker)
                seen = nx.Graph(model.edges)
                assert (len(seen),len(model.edges))==j.size()
                assert model.circuits==len(seen) and checked(seen,7,7)
                assert len(model.tables)==len(model.edges)==seen.number_of_edges()
                assert marker in model.tables[model.at][1][0,0][0] and state.inverted==inverted
                if old:
                    assert old.m==state.m and old.inverted==state.inverted
                old = state
                print("copies depth, polarity, cliques, order, contacts, ground XOR",
                      d,int(inverted),int(cliques),*j.size(),
                      round(float(1-p if inverted else p),9),flush=True)
                del model,seen,rows,raw,piece
    for cliques in (False,True):
        s = probe(example(cliques),0,7,False)
        j = Query(s,Arm(()),depth)
        lo,hi = certified(vacancy(s)*R**5,depth)
        assert hi<F(5,13) if cliques else lo>F(16,17)
        print("full depth arithmetic",depth,*j.size(),float(lo),float(hi),flush=True)


def price():
    # Use actual cut-vertex counts for every punctured graph. Simulate
    # outward bounds on the identical copies instead of materializing them.
    @cache
    def factor(arm):
        return (1+arm.odds())**-5
    work = []
    last = None
    for g,slack,expected in ((nx.complete_graph(8),None,9),
                             (example(False),F(1,256),255),
                             (example(True),F(1,256),57)):
        bias = (precision()[0]-slack/2) if slack else F(1,4)+F(1,1024)
        def test(j,trials):
            nonlocal last
            if last is None or j.source is not last[0]:
                last = j.source,vacancy(j.source)
            u = last[1]*factor(j.arm)
            lo,hi = certified(u,j.levels)
            assert hi-lo<F(1,1<<72)
            work.append((j.levels,j.size()[1],trials))
            return max(0,ceil((hi-bias)*trials)) if down else min(trials,int((lo+bias)*trials))
        for down in (0,1):
            answer = estimate(g,F(1,16),F(1,100),test,slack=slack)
            assert abs(answer-expected)<F(expected,16)
            print("end to end, truth, down, estimate",expected,down,float(answer),flush=True)
    print("probes and maxima",len(work),*(max(vals) for vals in zip(*work)),flush=True)


if __name__=="__main__":
    ports()
    exposed()
    naive()
    literal()
    price()
