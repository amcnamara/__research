"""Received old slots, frustrated cubic cuts, and exact signed marginal tables."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from types import SimpleNamespace

import networkx as nx

from binary_column_base_packing import LinearBasis
from branching_syndrome_tables_on_the_measured_sat_prism import (
    Boundaries, BranchShore, ShoreAlphabet, acquired_coordinates,
)
from check_fano_ports_on_branching_measured_prisms import typed
from check_packed_fano_choices_on_measured_prism_shores import attained_rank
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_recovered_sparse_prism_cut_laws import insertion_checks
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import CutShore,CutWork,choose
from planar_matchings_with_parities_on_reused_prism_ports import (
    recovered_rows, unconditioned_ports, PlaneShore,
)
from signed_cubic_cuts_of_the_measured_sat_prism import (
    CubicShore,Kernel,align,aligned_ground,cubic_edges,boundary_comparison,boundary_ground,
)


SQUARES = [(0,1,3,4),(0,2,3,5),(0,1,6,7),(1,2,7,8)]
K = list(product(range(3),range(3,6)))


def torus(side):
    assert side>=3
    cells = list(product(range(side),repeat=2))
    def cell(r,c):
        return 10*((r%side)*side+c%side)
    links = {}
    edges = []
    rows = []
    bad = set()
    tile = nx.Graph()
    for r,c in cells:
        first = cell(r,c)
        ids = []
        for u,v in K:
            ids.append([len(edges)])
            if u==2 and v==5:
                bad.add(len(edges))
            if u<=1 and v<=4:
                w = 6+2*u+(v-3)
                path = [(u,w),(w,v)]
                ids[-1].append(len(edges)+1)
            else:
                path = [(u,v)]
            for x,y in path:
                tile.add_edge(x,y)
                edges.append((first+x,first+y))
        rows.extend(tuple(j for i in row for j in ids[i]) for row in SQUARES)
        for a,b,v in ((7,6,cell(r,c+1)),(9,8,cell(r+1,c))):
            links[first,v],links[v,first] = (a,b),(b,a)
            edges.append((first+a,v+b))
    labels = {frozenset(e):i for i,e in enumerate(edges)}
    assert len(labels)==len(edges)
    def route(path):
        out = []
        for last,current,after in zip(path[-1:]+path[:-1],path,path[1:]+path[:1],strict=True):
            a = links[current,last][0]
            b,c = links[current,after]
            line = nx.shortest_path(tile,a,b)
            out.extend(labels[frozenset((current+u,current+v))] for u,v in zip(line,line[1:]))
            out.append(labels[frozenset((current+b,after+c))])
        rows.append(tuple(out))
    for r,c in cells[:-1]:
        route([cell(r,c),cell(r+1,c),cell(r+1,c+1),cell(r,c+1)])
    route([cell(i,0) for i in range(side)])
    route([cell(0,i) for i in range(side)])
    return edges,rows,bad


def plan(edges,rows,bad,restrict,*,degrees_expected=(3,)):
    degrees = Counter(v for e in edges for v in e)
    assert set(degrees.values())==set(degrees_expected)
    assert len(rows)==len(edges)-len(degrees)+nx.number_connected_components(nx.Graph(edges))
    span = LinearBasis()
    uses = Counter()
    for i,row in enumerate(rows):
        assert len(row)==len(set(row))
        assert all(d%2==0 for d in Counter(v for j in row for v in edges[j]).values())
        assert span.insert(sum(1<<j for j in row),i)
        uses.update(row)
    offsets = []
    slots = {}
    checks = []
    for j in range(len(edges)):
        start = len(offsets)
        offsets.extend([0,1]*max(0,(uses[j]-2)//2)+[0])
        chain = range(start,len(offsets))
        for a,b in zip(chain,chain[1:]):
            checks.append(((a,b),0))
        slots[j] = [i for i in chain for _ in range(1+(i==chain[0])+(i==chain[-1]))]
    for row in rows:
        checks.append((tuple(slots[i].pop() for i in row),len(bad.intersection(row))%2))
    if restrict:
        checks.append(((len(offsets),),1))
        offsets.append(0)
    return offsets,checks


def carrier(side=0,prism_second=False,seed=34003,*,joint=0,reverse=False):
    """All cycles are encoded via disjoint original pairs. One spare fixes the 1:3 ratio."""
    if side:
        first = torus(side)
    elif joint>1:
        first = ([(u+6*i,v+6*i) for i in range(joint) for u,v in K],
                 [tuple(9*i+j for j in row) for i in range(joint) for row in SQUARES],
                 {9*i+8 for i in range(joint)})
    else:
        first = K,SQUARES,{8}
    if prism_second:
        assert not side
        second = ([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)],
                  [(0,1,2),(3,4,5),(0,3,6,7),(1,4,7,8)],{1})
    else:
        if side and joint>1:
            distinct = {sorted(first[2])[r*side+c] for r,c in
                        product(range(0,side-1,2),repeat=2)}
        else:
            distinct = set(sorted(first[2])[:max(1,joint)])
        second = (first[0],first[1],first[2]-distinct)
        if reverse:
            first,second = second,first
    if joint:
        assert not prism_second and len(distinct)==joint
    else:
        assert not reverse
    return numbered_carrier(first,second,joint,seed)


def numbered_carrier(first,second,joint,seed,*,degrees_expected=(3,)):
    """Use only the public active and inactive slots, with optional coupled signs."""
    plans = [plan(*first,True,degrees_expected=degrees_expected),
             plan(*second,False,degrees_expected=degrees_expected)]
    size = len(plans[0][0])
    assert size==1+len(plans[1][0])
    length = max(4,2*((size+5)//6))
    prism = nx.circular_ladder_graph(length)
    edges = list(prism.edges)
    colors = nx.bipartite.color(prism)
    mapping = Random(seed).sample(range(len(edges)),size)
    rows = []
    twins = {}
    for flip,(offsets,checks) in enumerate(plans):
        slots = [0]*len(offsets)
        def use(i):
            j = slots[i]
            slots[i] += 1
            return (len(prism)+12*mapping[i]+(0 if colors[edges[mapping[i]][0]]^flip else 5)
                    +(3,4,2)[j]),j==2
        for j,(ids,rhs) in enumerate(checks):
            positions,signs = zip(*(use(i) for i in ids))
            b = (rhs+sum(offsets[i] for i in ids))%2
            if joint and j<len(plans[1][1]) and plans[0][1][j][1]!=plans[1][1][j][1]:
                active = (b+sum(signs))%2
                inactive = (len(ids)+sum(signs))%2
                if not flip:
                    twins[j] = positions,active,inactive
                else:
                    left,a,z = twins[j]
                    assert plans[0][1][j][0]==ids
                    combined = left+positions
                    if a^inactive^active^z:
                        combined += (len(prism)+12*j+int(not colors[edges[j][0]]),)
                    rows.append((combined,a^inactive))
                continue
            if (len(ids)+b)%2:
                positions += (len(prism)+12*j+int(not (colors[edges[j][0]]^flip)),)
            rows.append((positions,(b+sum(signs))%2))
    width = 2
    while (width+2)**2 <= length:
        width += 2
    for r,c in product(range(length//width),range(width)):
        i,j = r*width+c,length+c*(length//width)+r
        if i:
            rows.append(((i,j),colors[i]^colors[j]))
    positions = [x for sites,_ in rows for x in sites]
    assert len(twins)==joint
    assert len(set(positions))==len(positions) and 0 not in positions and colors[0]
    return SimpleNamespace(prism=prism,rows=rows,probe=0,graphs=(first,second))


def read(job):
    law,old,logical,fiber = typed(job,0)
    shores = [CubicShore(law,x,logical) for x in (old,old^((1<<law.n)-1))]
    expect_error(lambda:CutShore(law,old,logical),"frustrated")
    assert 3*shores[0].scale==shores[1].scale
    return law,logical,fiber,shores


def kernel_audit(edges):
    # Each edge can be omitted, equality, or disequality. Marginalize by brute force.
    vertices = tuple(range(6))
    count = 0
    largest = 0
    for signs in product((None,0,1),repeat=9):
        factors = [(u,v,b) for (u,v),b in zip(edges,signs,strict=True) if b is not None]
        k = Kernel(vertices,factors)
        mask = sum(1<<v for v in k.left)
        masses = Counter()
        for x in range(64):
            masses[x&mask] += 1<<sum((x>>u^x>>v)&1==b for u,v,b in factors)
        for v,(sites,den,nums,influence) in k.rules.items():
            largest = max(largest,influence)
            for x,a in masses.items():
                if x>>v&1:
                    continue
                b = masses[x|(1<<v)]
                index = sum((x>>u&1)<<i for i,u in enumerate(sites))
                assert nums[index]*(a+b)==den*b
                count += 1
    return count,largest


def alignment_audit(ss):
    order,omit,inverse,shift = align(ss)
    assert omit is not None
    for u in range(1<<ss[0].h):
        v = shift
        for j,i in enumerate(ss[0].forest):
            if (ss[0].costs[i][0]&u).bit_count()%2:
                v ^= inverse[j]
        for i,(m,b,w) in enumerate(ss[0].costs):
            t,c,z = ss[1].costs[order[i]]
            assert ((m&u).bit_count()+(t&v).bit_count()+b+c)%2==(i==omit)
        assert abs(ss[0].loss(u)-ss[1].loss(v))==1
    return 1<<ss[0].h


def small():
    rng = Random(12397)
    for fork in (False,True):
        job = carrier(prism_second=fork)
        law,logical,fiber,ss = read(job)
        assert [a.triples for a in ss]==[6,6+fork]
        core = align(ss)
        assert (core is None)==fork
        masses = [int(insertion_checks(a)) for a in ss]
        assert masses==[11178,33534 if fork else 37179]
        for i,(edges,_,bad) in enumerate(job.graphs):
            # Independent labelled coloring sum, all the way to the old counts.
            g = 3**(2+i)*sum(1<<sum(((x>>u^x>>v)&1)==(j in bad)
                                    for j,(u,v) in enumerate(edges)) for x in range(32))
            assert g==masses[i]
        for t in range(200):
            for a in ss:
                cols = [m for m,b,w in a.costs]
                for _ in range(50):
                    i,j = rng.sample(range(5),2)
                    cols = [m^(((m>>i)&1)<<j) for m in cols]
                rng.shuffle(cols)
                n,edges,basis,inv = cubic_edges(cols,5)
                assert n==a.triples and len(set(edges))==9
        if not fork:
            print("aligned letters",alignment_audit(ss))
        work = CutWork()
        result = Counter()
        for _ in range(96):
            x = aligned_ground(ss,core,rng,work) if core else choose(ss,rng,work).draw_exact(rng,work)
            assert assignment_syndrome(fiber.columns,x)==fiber.target
            result[x&1] += 1
        assert set(result)=={0,1}
        print("signed prism second, masses, XOR, draws, work",
              fork,masses,Fraction(masses[0],sum(masses)),dict(result),work,flush=True)
        print("all 3^9 subsets/signs, restored conditionals, maximum influence",
              kernel_audit(job.graphs[1][0]),flush=True)


def first_cell():
    # The second shore has no negative preference in this cell.
    internal = torus(3)[0][:13]
    assert len(set(internal))==13 and internal[-1]==(2,5)
    d = Counter()
    for outside in range(16):
        masses = [0,0]
        for x in range(1024):
            agrees = sum(((x>>u^x>>v)&1)==0 for u,v in internal)
            agrees += 4-((x>>6)^outside).bit_count()
            masses[(x>>2^x>>5)&1] += 1<<agrees
        d[Fraction(masses[1],sum(masses))] += 1
    assert d=={Fraction(2084,6837):2,Fraction(992,3183):8,
               Fraction(247,786):4,Fraction(238,759):2}
    odds = [(1+3*t)/6 for t in (min(d),max(d))]
    bounds = [r/(1+r) for r in odds]
    assert bounds==[Fraction(4363,18037),Fraction(509,2081)]
    assert bounds[1]+Fraction(1,256)+Fraction(1,1<<20)<Fraction(1,4)
    assert max(abs(p-Fraction(31,128)) for p in bounds)+Fraction(1,1<<20)<Fraction(1,256)
    assert 1/(1+9*odds[1])==Fraction(524,2051)
    assert Fraction(524,2051)-bounds[1]>2*(Fraction(1,256)+Fraction(1,1<<20))
    print("sixteen boundaries, XOR bounds",dict(d),bounds)


def growing():
    first_cell()
    for side in range(3,7):
        job = carrier(side)
        law,logical,fiber,ss = read(job)
        core = align(ss)
        assert core and core[1] is not None
        slots = law.n+12*len(law.ends)
        cap = sum(a.upper for a in ss)/sum(a.lower for a in ss)
        assert cap>slots**2
        enc = acquired_coordinates(fiber.columns)
        widths = []
        for i,a in enumerate(ss):
            assert a.h==10*side**2-1 and a.triples==a.h+1 and a.k==1
            assert len(a.costs)==15*side**2
            graph = nx.Graph(a.edges)
            assert nx.is_connected(graph) and not nx.check_planarity(graph)[0]
            assert len(job.graphs[i][2])==side**2-i
            expect_error(lambda:CutShore(law,a.old,logical),"frustrated")
            if side==3:
                tabs,roots,checks = recovered_rows(law,a.old,logical)
                ports,_ = unconditioned_ports(tabs,roots)
                rank = attained_rank(ports,roots,checks,a.h)
                assert rank==5*side**2+1
                expect_error(lambda:PlaneShore(law,a.old,logical),"parity rank")
                print("attained parity rank, budget",rank,(len(ports.graph)+len(tabs)).bit_length())
            labels = [tuple(map(enc,row)) for row in ShoreAlphabet(law,a.old,fiber).labels]
            widths.append(Boundaries(labels,None).width)
            if side>=5:
                expect_error(lambda:BranchShore(law,a.old,fiber,slots.bit_length()),"syndrome width")
        work = CutWork()
        rng = Random(29781+side)
        bits = []
        for _ in range(16):
            x = aligned_ground(ss,core,rng,work)
            assert assignment_syndrome(fiber.columns,x)==fiber.target
            bits.append(x&1)
        assert set(bits)=={0,1}
        print("side, old edges, net terms, widths, limit, packed bound, shared, updates, first shore",
              side,len(law.ends),len(ss[0].costs),widths,slots.bit_length(),float(cap),
              work.shared,work.steps,sum(bits),flush=True)


def simultaneous():
    for side,joint in ((0,1),(0,2),(3,1),(4,4),(5,4),(6,9)):
        jobs = [carrier(side,joint=joint,reverse=flip) for flip in (False,True)]
        assert [p for p,b in jobs[0].rows]==[p for p,b in jobs[1].rows]
        assert sum(x!=y for x,y in zip(*(j.rows for j in jobs),strict=True))==joint
        rng = Random(3927+side)
        totals = []
        for flip,job in enumerate(jobs):
            law,old,logical,fiber = typed(job,0)
            ss = [CubicShore(law,x,logical) for x in (old,old^((1<<law.n)-1))]
            assert 3*ss[0].scale==ss[1].scale
            assert (align(ss) is not None)==(joint==1)
            comp = boundary_comparison(ss)
            assert comp and len(comp[1])==joint and comp[0]==1-flip
            ratios = Counter(Fraction(t[flip],t[1-flip]) for b,rows in comp[1] for t in rows)
            if side:
                assert min(ratios)==Fraction(4363,4558) and max(ratios)==Fraction(509,524)
                assert sum(ratios.values())==16*joint
                assert all(len(b)==4 for b,rows in comp[1])
            else:
                assert ratios=={Fraction(46,51):joint}
                a,b = map(insertion_checks,ss)
                assert a/b==Fraction(1,3)*Fraction(46,51)**(joint*(1-2*flip))
                totals.append(a+b)
            for i,shore in enumerate(ss):
                if side or i==flip:
                    expect_error(lambda:CutShore(law,shore.old,logical),"frustrated")
                if side==6:
                    expect_error(lambda:BranchShore(law,shore.old,fiber,
                                 (law.n+12*len(law.ends)).bit_length()),"syndrome width")
            work = CutWork()
            trials = 16 if side else 128
            hits = 0
            for _ in range(trials):
                x = boundary_ground(ss,comp,rng,work)
                assert assignment_syndrome(fiber.columns,x)==fiber.target
                hits += x&1
            print("joint side, switches, reverse, proposals, exact cuts, steps, first shore",
                  side,joint,flip,work.shared,work.draws,work.steps,hits,flush=True)
        if not side:
            assert totals[0]!=totals[1]


if __name__=="__main__":
    growing()
    simultaneous()
    small()
