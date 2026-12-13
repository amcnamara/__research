"""Check the received degree-four frames, prefix updates and two opposing signed shores."""

from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from random import Random

import networkx as nx

from binary_column_base_packing import LinearBasis
from branching_syndrome_tables_on_the_measured_sat_prism import (
    Boundaries, BranchShore, ShoreAlphabet, acquired_coordinates,
)
from check_fano_ports_on_branching_measured_prisms import typed
from check_packed_fano_choices_on_measured_prism_shores import attained_rank
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_recovered_sparse_prism_cut_laws import insertion_checks
from check_signed_cubic_indicator_recovery import numbered_carrier
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import CutShore,CutWork,choose
from four_valent_hubs_in_signed_prism_cut_laws import HubShore,hub_frame,fixed_elimination
from planar_matchings_with_parities_on_reused_prism_ports import (
    recovered_rows, unconditioned_ports, PlaneShore,
)
from signed_cubic_cuts_of_the_measured_sat_prism import (
    CubicShore,Kernel,align,aligned_ground,boundary_comparison,boundary_ground,
)


K = list(product(range(3),range(3,7)))
SQUARES = [(0,1,4,5),(0,1,8,9),(0,2,4,6),(1,2,9,10),(2,3,6,7),(4,7,8,11)]
TILE = [e for e in K if e not in ((0,3),(1,4))]
BASE = [(0,1,7,8),(0,2,7,9),(1,2,4,5),(3,5,6,9)]


def torus(side):
    assert side>=3
    cells = list(product(range(side),repeat=2))
    def start(r,c):
        return 7*((r%side)*side+c%side)
    edges,rows = [],[]
    links = {}
    bad,selected = set(),set()
    for r,c in cells:
        first = start(r,c)
        center = len(edges)+TILE.index((2,5))
        bad.add(center)
        if not r%2 and not c%2 and r<side-1 and c<side-1:
            selected.add(center)
        rows.extend(tuple(len(edges)+i for i in row) for row in BASE)
        edges.extend((first+u,first+v) for u,v in TILE)
        for u,v,to in ((0,3,start(r,c+1)),(1,4,start(r+1,c))):
            links[first,to],links[to,first] = (u,v),(v,u)
            edges.append((first+u,to+v))
    labels = {frozenset(e):i for i,e in enumerate(edges)}
    assert len(labels)==len(edges)
    tile = nx.Graph(TILE)
    tile.remove_edge(2,5)
    def route(path):
        out = []
        for prev,now,nxt in zip(path[-1:]+path[:-1],path,path[1:]+path[:1],strict=True):
            a = links[now,prev][0]
            b,c = links[now,nxt]
            line = nx.shortest_path(tile,a,b)
            out.extend(labels[frozenset((now+u,now+v))] for u,v in zip(line,line[1:]))
            out.append(labels[frozenset((now+b,nxt+c))])
        rows.append(tuple(out))
    for r,c in cells[:-1]:
        route([start(r,c),start(r+1,c),start(r+1,c+1),start(r,c+1)])
    route([start(i,0) for i in range(side)])
    route([start(0,i) for i in range(side)])
    assert len(rows)==5*side**2+1 and len(selected)==(side//2)**2
    return edges,rows,bad,selected


def carrier(side=0,reverse=False,contest=False):
    if side:
        edges,rows,bad,selected = torus(side)
        a,b,joint = bad,bad-selected,len(selected)
    else:
        edges,rows = K,SQUARES
        a,b,joint = ({1,10},{0},0) if contest else ({10},set(),1)
    if reverse:
        a,b = b,a
    return numbered_carrier((edges,rows,a),(edges,rows,b),joint,9183,degrees_expected=(3,4))


def acquire(job):
    law,old,logical,fiber = typed(job,0)
    ss = [HubShore(law,x,logical) for x in (old,old^((1<<law.n)-1))]
    for i,shore in enumerate(ss):
        expect_error(lambda:CubicShore(law,shore.old,logical),"cubic presentation")
        if job.graphs[i][2]:
            expect_error(lambda:CutShore(law,shore.old,logical),"frustrated")
    assert 3*ss[0].scale==ss[1].scale
    return law,logical,fiber,ss


def subgraphs():
    # Forest gauge orbits of all 3^12 choices of absent/positive/negative.
    checked,entries,covered = 0,0,0
    maximum = Fraction()
    for support in range(1<<12):
        span = LinearBasis()
        tree,chords = [],[]
        for i,(u,v) in enumerate(K):
            if support>>i&1:
                target = tree if span.insert((1<<u)^(1<<v),i) else chords
                target.append((u,v))
        for bits in range(1<<len(chords)):
            factors = [(u,v,0) for u,v in tree]+[
                (u,v,bits>>j&1) for j,(u,v) in enumerate(chords)]
            # Retain all three hubs even on an empty prefix.
            k = Kernel(range(7),factors,range(3,7))
            assert k.left==(0,1,2)
            checked += 1
            covered += 1<<len(tree)
            masses = [0]*8
            for x in range(128):
                masses[x&7] += 1<<sum(((x>>u^x>>v)&1)==b for u,v,b in factors)
            for v,(sites,den,nums,influence) in k.rules.items():
                maximum = max(maximum,influence)
                for x,a in enumerate(masses):
                    if x>>v&1:
                        continue
                    b = masses[x|(1<<v)]
                    word = sum((x>>u&1)<<j for j,u in enumerate(sites))
                    assert nums[word]*(a+b)==den*b
                    entries += 1
    assert covered==3**12 and maximum<=Fraction(4,5)
    print("signed subgraphs, sign orbits, conditionals, maximum influence",
          covered,checked,entries,maximum,flush=True)


def all_contexts():
    # A fresh outside variable per use. Identifications can only decrease row-sum bounds.
    limits = []
    for d in range(5):
        values = []
        for a in range(d+1):
            b = d-a
            others = list(range(5,5+a+2*b))
            factors = [(0,i+1,0) for i in range(4)]
            for i in range(a):
                factors.append((1+i,others[i],0))
            for i in range(b):
                for j in range(2):
                    factors.append((1+i+a,others[a+2*i+j],0))
            table = Kernel(range(5+len(others)),factors,(1,2,3,4))
            values.append(table.rules[0][3])
        assert max(values)==Fraction(d,5)
        limits.append(tuple(values))
    print("prefixes by effective degree and number of two-edge stars",limits)


def compact():
    rng = Random(7133)
    for reverse,contest in ((False,False),(True,False),(False,True)):
        job = carrier(reverse=reverse,contest=contest)
        law,logical,fiber,ss = acquire(job)
        core = align(ss)
        assert (core is None)==contest and boundary_comparison(ss) is None
        masses = [int(insertion_checks(a)) for a in ss]
        for i,a in enumerate(ss):
            _,_,bad = job.graphs[i]
            actual = 3**(5+i)*sum(1<<sum(((x>>u^x>>v)&1)==(j in bad)
                                          for j,(u,v) in enumerate(K)) for x in range(64))
            assert actual==masses[i]
            assert len(a.stars)==7 and len(a.eliminate)==4 and not a.discarded
            assert a.k==2
            for _ in range(80):
                cols = [m for m,b,w in a.costs]
                for _ in range(30):
                    x,y = rng.sample(range(6),2)
                    cols = [m^(((m>>x)&1)<<y) for m in cols]
                rng.shuffle(cols)
                stars,drop,edges,_,_ = hub_frame(cols,6)
                assert len(fixed_elimination(stars,edges))==4 and not drop
        work = CutWork()
        vals = []
        for _ in range(64):
            word = (choose(ss,rng,work).draw_exact(rng,work) if contest
                    else aligned_ground(ss,core,rng,work))
            assert assignment_syndrome(fiber.columns,word)==fiber.target
            vals.append(word&1)
        assert set(vals)=={0,1}
        print("reversed, prefix contest, masses, XOR, first shore, work",
              reverse,contest,masses,Fraction(masses[0],sum(masses)),sum(vals),work,flush=True)
    # All four-valent K5 has stars but cannot pass the independent-neighbor test.
    k5 = [((1<<u)^(1<<v))&15 for u,v in combinations(range(5),2)]
    stars,drop,edges,_,_ = hub_frame(k5,4)
    assert len(stars)==5 and not drop
    expect_error(lambda:fixed_elimination(stars,edges),"independent low sites")
    print("K5 control rejected after star acquisition")


def linked():
    for side in range(3,7):
        jobs = [carrier(side,flip) for flip in (False,True)]
        switches = (side//2)**2
        assert [r for r,b in jobs[0].rows]==[r for r,b in jobs[1].rows]
        assert sum(x!=y for x,y in zip(*(j.rows for j in jobs),strict=True))==switches
        for flip,job in enumerate(jobs):
            law,logical,fiber,ss = acquire(job)
            enc = acquired_coordinates(fiber.columns)
            slots = law.n+12*len(law.ends)
            widths = []
            cap = sum(a.upper for a in ss)/sum(a.lower for a in ss)
            assert cap>slots**2
            for a in ss:
                assert a.h==7*side**2-1 and len(a.edges)==12*side**2 and a.k==1
                assert Counter(map(len,a.stars))=={3:4*side*side,4:3*side*side}
                assert Counter(map(len,a.discarded))=={4:side**2}
                assert len(a.eliminate)==4*side**2
                g = nx.Graph(a.edges)
                assert nx.is_bipartite(g) and not nx.check_planarity(g)[0]
                if side==3:
                    assert nx.node_connectivity(g)==3
                    tabs,roots,checks = recovered_rows(law,a.old,logical)
                    ports,_ = unconditioned_ports(tabs,roots)
                    rank = attained_rank(ports,roots,checks,a.h)
                    assert rank==5*side**2+1
                    expect_error(lambda:PlaneShore(law,a.old,logical),"parity rank")
                    assert (len(ports.graph)+len(tabs)).bit_length()==11
                labels = [tuple(map(enc,row)) for row in ShoreAlphabet(law,a.old,fiber).labels]
                widths.append(Boundaries(labels,None).width)
                if side>=4:
                    expect_error(lambda:BranchShore(law,a.old,fiber,slots.bit_length()),"syndrome width")
            core = align(ss)
            assert (core is not None)==(switches==1)
            cmp = boundary_comparison(ss)
            assert cmp and cmp[0]==1-flip and len(cmp[1])==switches
            values = Counter(Fraction(t[flip],t[1-flip]) for b,table in cmp[1] for t in table)
            assert min(values)==Fraction(13,15) and max(values)==Fraction(86,93)
            assert sum(values.values())==16*switches
            rng = Random(3281+side)
            work = CutWork()
            outputs = []
            for _ in range(12):
                word = boundary_ground(ss,cmp,rng,work)
                assert assignment_syndrome(fiber.columns,word)==fiber.target
                outputs.append(word&1)
            print("side, flip, old edges, switches, widths, limit, packed, first, work",side,
                  flip,len(law.ends),switches,widths,slots.bit_length(),float(cap),
                  sum(outputs),work,flush=True)


if __name__=="__main__":
    all_contexts()
    subgraphs()
    compact()
    linked()
