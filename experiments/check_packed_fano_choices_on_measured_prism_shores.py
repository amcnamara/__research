"""Signed A indicators on real ornament slots. No source labels enter the receiver."""

from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations
from math import isqrt
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_fano_ports_on_branching_measured_prisms import typed
from information_bases_on_surviving_measured_prism_shores import InformationShore
from branching_syndrome_tables_on_the_measured_sat_prism import BranchShore
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import JoinedShore
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneShore, edge, recovered_rows, reduce_equations, unconditioned_ports,
)
from signed_prism_ports_as_general_perfect_matchings import GeneralShore
from readout_frontier import basis_insert


def design(k, seed=13267):
    """k=1 is the 24-edge physical replay. k>=4 gives the growing family."""
    assert k==1 or k>=4
    m = 3 if k==1 else 3<<(k-3)
    d,t = (1,5) if k==1 else (m,9)
    lights = list(range(d,d+m))
    factors = list(combinations(range(d),2))
    factors.extend((u,v) for u in lights for v in range(k))
    for j in range(0,m,3):
        group = tuple(lights[j:j+3])
        factors.extend(combinations(group,2))
        factors.append(group)
    if k!=1:
        factors.extend((lights[j+1],lights[j+2],lights[(j+3)%m]) for j in range(0,m,3))

    # Each original x or z has a net preference of one copy irrespective of fanout.
    offsets = []
    def new(values):
        start = len(offsets)
        offsets.extend(values)
        return list(range(start,len(offsets)))
    times = Counter(i for f in factors for i in f)
    times.update(lights)
    chains = []
    for i in range(d+m):
        half = max(0,(times[i]-2)//2)
        chains.append(new([0,1]*half+[0]))
        assert times[i]<=len(chains[-1])+2
    gate = new([0]*len(factors))
    mark = new([0]*t)
    query = new([0,1])
    side = max(4,2*((len(offsets)+5)//6))
    prism = nx.circular_ladder_graph(side)
    edges = list(prism.edges())
    colors = nx.bipartite.color(prism)
    assignment = Random(seed).sample(range(len(edges)),len(offsets))
    slots = defaultdict(int)
    rows = []

    def slot(edge):
        j = slots[edge]
        slots[edge] += 1
        u,_ = edges[assignment[edge]]
        return len(prism)+12*assignment[edge]+(0 if colors[u] else 5)+(3,4,2)[j],offsets[edge]^(j==2)

    def impose(ids):
        ports = [slot(i) for i in ids]
        rows.append((tuple(pos for pos,_ in ports),sum(bit for _,bit in ports)%2))

    for path in chains+[mark,query]:
        for a,b in zip(path,path[1:]):
            impose([a,b])
    free = [[j for j in path for _ in range(3-slots[j])] for path in chains]
    for f,g in zip(factors,gate,strict=True):
        impose([g]+[free[v].pop() for v in f])
    impose([query[0]]+[free[v].pop() for v in lights])
    probe,flip = slot(query[1])
    assert flip
    # Query denotes the complement of the light XOR if this slot reads A.
    # Pass to a complementary port so the named XOR is the light XOR itself.
    probe,flip = slot(query[1])
    assert not flip
    impose([query[0],mark[0]])
    rung = next(i for i,(u,v) in enumerate(edges) if abs(u-v)==side)
    rows.insert(0,((len(prism)+12*rung,),colors[edges[rung][1]]))
    width = 2*(isqrt(side)//2)
    depth = side//width
    for r in range(depth):
        for c in range(width):
            i,j = r*width+c,side+c*depth+r
            rows.insert(0,((i,j),colors[i]^colors[j]))
    all_positions = [i for scope,_ in rows for i in scope]
    assert len(set(all_positions))==len(all_positions) and probe not in all_positions
    return SimpleNamespace(rows=rows,probe=probe,prism=prism,k=k,d=d,m=m,t=t,factors=factors,
                           chains=chains,choice_count=len(offsets),assignment=assignment)


def count_direct(job,sign):
    # Assign the original x,z letters before all equalities, without using the reader.
    out = [0,0]
    for x in range(1<<(job.d+job.m)):
        ones = sum(len(path)//2+((x>>i)&1) for i,path in enumerate(job.chains))
        ones += sum(sum(x>>i&1 for i in f)%2 for f in job.factors)
        parity = (x>>job.d).bit_count()%2
        ones += job.t*(sign^parity)+1
        out[parity] += (1<<(job.choice_count-ones))*3**(len(job.prism.edges())-job.choice_count)
    return out


def atom_tests(job,sign,shore,fiber):
    counts = [0,0]
    total = Fraction(0)
    rng = Random(313367)
    for v in range(1<<shore.h):
        # Independently price the uniform basis selection and inverse coordinates.
        proposal = Fraction(0)
        for b in shore.bases:
            cost = sum((mask&v).bit_count()%2 != s for mask,s in (shore.tickets[i] for i in b))
            proposal += Fraction(1<<(shore.k*(shore.h-cost)),((1<<shore.k)+1)**shore.h)
        proposal /= shore.k
        assert proposal*shore.normalizer==shore.envelope(v)
        total += proposal
        assert Fraction(1,1<<shore.loss(v)) <= shore.envelope(v)
        word = shore.lift(v,rng)
        assert assignment_syndrome(fiber.columns,word)==fiber.target
        # Count all physical three-letter choices mapping to this indicator word.
        ways = 1
        for e,fill in enumerate(shore.fills):
            used = (word>>(shore.n+12*e))&4095
            assert used in fill
            ways *= (3 if e not in shore.forms else 2-int(fill.index(used)==shore.forms[e][0]))
        assert ways==shore.scale>>shore.loss(v)
        counts[(word>>job.probe)&1] += ways
    assert total==1 and counts==count_direct(job,sign)
    print("exact atoms, measured XOR counts",1<<shore.h,counts)


def ranks(job,s):
    vec = [s.forms[e][1] for e in job.assignment]
    # Each cluster is really a Fano restriction, even in the received coordinates.
    units = [vec[path[0]] for path in job.chains]
    basis = {}
    assert all(basis_insert(basis,m) for m in units)
    assert len(basis)==s.h
    masks = set(vec)
    for i,v in enumerate(units[:job.d]):
        assert all(v^other in masks for other in units[:i])
    for i in range(job.d,len(units),3):
        a,b,c = units[i:i+3]
        assert {a,b,c,a^b,b^c,c^a,a^b^c} <= masks
    assert len(set(i for b in s.bases for i in b))==s.h*s.k
    for b in s.bases:
        basis = {}
        assert all(basis_insert(basis,s.tickets[i][0]) for i in b)
        assert len(basis)==s.h


def attained_rank(ports,roots,checks,h):
    """Use true matching differences, including all changes to degree-reduced marks."""
    graph = ports.graph
    labels,_,rank = reduce_equations(graph,ports.taps,checks)
    assert nx.number_connected_components(graph)==len(roots)==len(ports.taps)
    basis = {}
    used = set()
    for u,v,_ in ports.taps.values():
        comp = graph.subgraph(nx.node_connected_component(graph,u)).copy()
        assert used.isdisjoint(comp)
        used.update(comp)
        one = list(nx.max_weight_matching(comp.subgraph(set(comp)-{u,v}),maxcardinality=True))+[(u,v)]
        comp.remove_edge(u,v)
        zero = list(nx.max_weight_matching(comp,maxcardinality=True))
        assert 2*len(one)==2*len(zero)==len(comp)
        delta = 0
        for a,b in zero+one:
            delta ^= labels[edge(a,b)]
        basis_insert(basis,delta)
    assert len(basis)==rank==len(roots)-h
    return rank


def check():
    for k in (1,4,5,6,7):
        job = design(k)
        if k>1:
            assert job.d==job.m and (job.d>=2*k-1 or (k,job.d)==(4,6))
        for sign in (0,1):
            law,old,logical,fiber = typed(job,sign)
            s = InformationShore(law,old,logical)
            ranks(job,s)
            assert s.h==job.m+job.d and s.k>=k and s.upper/s.lower<1100
            assert s.loss(s.witness)<=job.t*sign
            if k<=4:
                atom_tests(job,sign,s,fiber)
            if k<=5:
                expect_error(lambda: GeneralShore(law,old,logical),"more than two")
                expect_error(lambda: JoinedShore(law,old,logical),"connected matching graph")
                tabs,roots,checks = recovered_rows(law,old,logical)
                ports,_ = unconditioned_ports(tabs,roots)
                rank = attained_rank(ports,roots,checks,s.h)
                limit = (len(ports.graph)+len(tabs)).bit_length()
                if k>1:
                    assert rank>limit
                    expect_error(lambda: PlaneShore(law,old,logical),"parity rank")
                print("prior planar extra rank and budget",rank,limit)
                w = (law.n+12*len(law.ends)).bit_length()
                if k==5:
                    expect_error(lambda: BranchShore(law,old,fiber,w),"syndrome width")
                else:
                    previous = BranchShore(law,old,fiber,w)
                    assert previous.count==sum(count_direct(job,sign))
                    print("prior acquired width and count",previous.width,previous.count)
            if k>=6:
                assert s.k==k
                assert s.h==3<<(k-2)
                assert s.normalizer<Fraction(17,8)
                assert s.loss(s.witness)==9*sign
            print("k, sign, old edges, restricted rank, packed bases, trial cap",
                  k,sign,len(law.ends),s.h,s.k,float(s.upper/s.lower),flush=True)


if __name__=="__main__":
    check()
