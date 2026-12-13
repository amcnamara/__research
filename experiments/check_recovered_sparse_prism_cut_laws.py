"""Build disjoint measured prism ports with two independent active cut spaces."""

from fractions import Fraction
from itertools import combinations,product
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_fano_ports_on_branching_measured_prisms import typed
from check_packed_fano_choices_on_measured_prism_shores import attained_rank
from branching_syndrome_tables_on_the_measured_sat_prism import (
    Boundaries, BranchShore, ShoreAlphabet, acquired_coordinates,
)
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import (
    CutShore, CutWork, choose, cut_letters, recover_frame, shared_ground, shared_core, transition,
    verify_frame,
)
from information_bases_on_surviving_measured_prism_shores import InformationShore
from planar_matchings_with_parities_on_reused_prism_ports import (
    recovered_rows, unconditioned_ports, PlaneShore,
)
from signed_prism_ports_as_general_perfect_matchings import GeneralShore


def entire_grid(s):
    graph = nx.Graph()
    for r,c in product(range(s),repeat=2):
        start = 6*(s*r+c)
        graph.add_edges_from((start+i,start+j) for i in range(3) for j in range(3,6))
        if c:
            graph.add_edge(start-6+1,start)
        if r:
            graph.add_edge(start-6*s+4,start+3)
    return graph


def cone(graph,fanout):
    """Complementary copies give one effective unit field on every vertex."""
    counts = []
    offsets = []
    def add(b):
        offsets.append(b)
        counts.append(0)
        return len(counts)-1
    def slot(i):
        counts[i] += 1
        assert counts[i]<=3
        return i
    checks = []
    chains = {}
    for v in graph:
        copies = [add(b) for b in ([0] if fanout[v]==3 else [0,1,0])]
        for a,b in zip(copies,copies[1:]):
            checks.append((slot(a),slot(b)))
        chains[v] = [i for i in copies for _ in range(3-counts[i])]
    for v,w in graph.edges():
        checks.append((slot(chains[v].pop()),slot(chains[w].pop()),slot(add(0))))
    return offsets,checks


def carrier(s=0,seed=52333):
    """A small K3,3 versus triangle or two growing apex graphs on opposite shores."""
    if not s:
        plans = [([0]*9,[(0,1,3,4),(0,2,3,5),(0,1,6,7),(1,2,7,8)]),
                 ([0]*3,[(0,1,2)])]
    else:
        full = entire_grid(s)
        other = full.copy()
        if s>=2:
            other.remove_edge(1,6)
        else:
            other.remove_edge(0,3)
        plans = [cone(g,full.degree) for g in (full,other)]
    size = max(len(plan[0]) for plan in plans)
    side = max(4,2*((size+5)//6))
    prism = nx.circular_ladder_graph(side)
    edges = list(prism.edges)
    colors = nx.bipartite.color(prism)
    rng = Random(seed)
    rows = []
    mapping = rng.sample(range(len(edges)),size)
    for flip,(offsets,checks) in enumerate(plans):
        slots = [0]*len(offsets)
        def use(i):
            u,_ = edges[mapping[i]]
            j = slots[i]
            slots[i] += 1
            return len(prism)+12*mapping[i]+(0 if colors[u]^flip else 5)+(3,4,2)[j],j==2
        for j,ids in enumerate(checks):
            positions,signs = zip(*(use(i) for i in ids))
            # A spare middle reading is zero on this shore, one on the opposite.
            if (len(ids)+sum(offsets[i] for i in ids))%2:
                pos = int(not(colors[edges[j][0]]^flip))
                positions += (len(prism)+12*j+pos,)
            rows.append((positions,(sum(signs)+sum(offsets[i] for i in ids))%2))
    width = 2
    while (width+2)**2 <= side:
        width += 2
    for r,c in product(range(side//width),range(width)):
        i,j = r*width+c,side+c*(side//width)+r
        if i!=0:
            rows.append(((i,j),colors[i]^colors[j]))
    probe = 0
    assert colors[probe]
    rows.append(rows.pop(0))
    positions = [x for sites,_ in rows for x in sites]
    assert len(set(positions))==len(positions) and probe not in positions
    return SimpleNamespace(prism=prism,rows=rows,probe=probe,plans=plans)


def bond_kernel(edges,n):
    # Every bond state and every single-coordinate cover of the inclusion order.
    adjacency = {v:[] for v in range(n)}
    for j,(u,v) in enumerate(edges):
        adjacency[u].append((v,1<<j))
        adjacency[v].append((u,1<<j))
    states = range(1<<len(edges))
    mass = []
    for x in states:
        graph = nx.Graph()
        graph.add_nodes_from(range(n))
        graph.add_edges_from(e for j,e in enumerate(edges) if x>>j&1)
        mass.append(1<<nx.number_connected_components(graph))
    assert sum(mass)==sum(1<<sum(not ((bits>>u^bits>>v)&1) for u,v in edges)
                          for bits in range(1<<n))
    balance,order = 0,0
    for x in states:
        for j in range(len(edges)):
            after = [transition(edges,adjacency,x,j,b) for b in range(4)]
            y = x^(1<<j)
            reverse = [transition(edges,adjacency,y,j,b) for b in range(4)]
            assert set(after)<={x,y}
            assert mass[x]*after.count(y)==mass[y]*reverse.count(x)
            balance += 1
            for t in range(len(edges)):
                if x>>t&1:
                    continue
                for b,lower in enumerate(after):
                    upper = transition(edges,adjacency,x|(1<<t),j,b)
                    assert not lower & ~upper
                    order += 1
    return balance,order


def insertion_checks(s):
    values = [Fraction(s.constant,1<<s.h)]*(1<<s.h)
    for mask,sign,_ in s.costs:
        last = sum(values)
        different = sum(v for x,v in enumerate(values) if (x&mask).bit_count()%2!=sign)
        r = 3*different/(4*last)
        assert 0<=r<=Fraction(3,4)
        values = [v/2 if (x&mask).bit_count()%2!=sign else v for x,v in enumerate(values)]
        assert sum(values)==last*(1-2*r/3)
    assert all(v==(s.scale>>s.loss(x)) for x,v in enumerate(values))
    return sum(values)


def small():
    job = carrier()
    law,old,logical,fiber = typed(job,0)
    shores = [CutShore(law,x,logical) for x in (old,old^((1<<law.n)-1))]
    assert [s.method for s in shores]==["three-edge cuts","first basis"]
    assert shared_core(shores) is None
    assert [insertion_checks(s) for s in shores]==[37179,275562]
    assert Fraction(37179,37179+275562)==Fraction(17,143)
    print("K3,3 detailed balance rows, coupled inclusions",bond_kernel(shores[0].edges,6))
    print("K3 detailed balance rows, coupled inclusions",bond_kernel(shores[1].edges,3))
    law,old,bad,_ = typed(job,1)
    expect_error(lambda:CutShore(law,old,bad),"frustrated")
    assert InformationShore(law,old,bad).lower>0
    work = CutWork()
    rng = Random(3959)
    modes = []
    for _ in range(48):
        selected = choose(shores,rng,work)
        modes.append(selected.h)
        word = selected.draw_exact(rng,work)
        assert assignment_syndrome(fiber.columns,word)==fiber.target
    assert set(modes)=={2,5}
    print("root contest, count on K3,3, work",modes.count(5),work)
    # A prefix with no edges still carries all vertex colors.
    assert len({tuple(cut_letters(range(3),[],rng,work).values()) for _ in range(256)})==8
    independent = 0
    for trial in range(250):
        # Change coordinates and labelled edge order before recognition.
        for s in shores:
            masks = [m for m,_,_ in s.costs]
            for _ in range(20):
                i,j = rng.sample(range(s.h),2)
                masks = [m^(((m>>i)&1)<<j) for m in masks]
            rng.shuffle(masks)
            method,edges = recover_frame(masks,s.h)
            verify_frame(masks,s.h,edges)
            assert method==s.method
            independent += 1
    print("unmarked recovered frames",independent)


def growing():
    # An isolated K3,3 cell with six apex edges bounds the entire partition from above.
    unit = entire_grid(1)
    z = sum(Fraction(1,1<<(x.bit_count()+sum((x>>i^x>>j)&1 for i,j in unit.edges)))
            for x in range(64))
    assert z==Fraction(3461,2048) and (Fraction(9,8)**6)>z
    for s in range(1,7):
        job = carrier(s)
        law,old,logical,fiber = typed(job,0)
        slots = law.n+12*len(law.ends)
        letters = (old,old^((1<<law.n)-1))
        shores = [CutShore(law,x,logical) for x in letters]
        assert all(a.method=="triangle counts" and a.h==6*s*s and a.k<=2 for a in shores)
        assert 3*shores[0].scale==2*shores[1].scale
        core = shared_core(shores)
        assert core is not None and list(map(len,core[1]))==[1,0]
        assert len(core[0])==17*s*s-2*s-1
        prior_cap = sum(a.upper for a in shores)/sum(a.lower for a in shores)
        if s>=4:
            assert prior_cap>slots**2
        if s==1:
            assert [insertion_checks(a) for a in shores]==[1495152,2601072]
        enc = acquired_coordinates(fiber.columns)
        widths = []
        for a in shores:
            labels = [tuple(map(enc,row)) for row in ShoreAlphabet(law,a.old,fiber).labels]
            widths.append(Boundaries(labels,None).width)
            if s==6:
                expect_error(lambda:BranchShore(law,a.old,fiber,slots.bit_length()),"syndrome width")
            if s<=2:
                tabs,roots,checks = recovered_rows(law,a.old,logical)
                ports,_ = unconditioned_ports(tabs,roots)
                rank = attained_rank(ports,roots,checks,a.h)
                assert rank==len(a.edges)-a.h
                limit = (len(ports.graph)+len(tabs)).bit_length()
                if rank>limit:
                    expect_error(lambda:PlaneShore(law,a.old,logical),"parity rank")
                expect_error(lambda:GeneralShore(law,a.old,logical),"more than two")
                print("side, attained parity rank, budget",s,rank,limit)
        rng = Random(1888+s)
        work = CutWork()
        returned = set()
        for _ in range(12):
            y = shared_ground(shores,core,rng,work)
            assert assignment_syndrome(fiber.columns,y)==fiber.target
            returned.add(y&1)
        assert returned=={0,1}
        print("side, old edges, shared masks, prior widths, budget, basis cap, shared trials, steps",
              s,len(law.ends),len(core[0]),widths,slots.bit_length(),float(prior_cap),
              work.shared,work.steps,flush=True)


if __name__=="__main__":
    small()
    growing()
