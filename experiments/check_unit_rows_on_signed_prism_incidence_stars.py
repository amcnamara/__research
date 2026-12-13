"""Bounded control at degree five. The system is recovered from actual old prism slots."""

from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from random import Random

import networkx as nx

from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from check_fano_ports_on_branching_measured_prisms import typed
from check_signed_cubic_indicator_recovery import numbered_carrier
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import CutShore,CutWork
from four_valent_hubs_in_signed_prism_cut_laws import HubShore
from permutation_sweeps_at_unit_prism_influence import Sweep,SweepShore,align,rules,signed_ground,sweep


def steiner(skip):
    triples = sorted(tuple(sorted((i+j)%13 for j in base))
                     for base in ((0,1,4),(0,2,7)) for i in range(13))
    assert len(triples)==26 and len(set(p for row in triples for p in combinations(row,2)))==78
    triples = [row for row in triples if not skip or 0 not in row]
    edges = [(u-skip,13-skip+j) for j,t in enumerate(triples) for u in t]
    assert set(Counter(v for v,b in edges).values())=={6-skip}
    return edges


def system(reverse):
    edges = steiner(1)
    graph = nx.Graph(edges)
    assert nx.node_connectivity(graph)==3 and nx.girth(graph)==6
    tree = nx.bfs_tree(graph,0).to_undirected()
    index = {frozenset(edge):i for i,edge in enumerate(edges)}
    rows = []
    chords = []
    for i,(u,v) in enumerate(edges):
        if tree.has_edge(u,v):
            continue
        path = nx.shortest_path(tree,u,v)
        rows.append((i,)+tuple(index[frozenset((a,b))] for a,b in zip(path,path[1:])))
        chords.append(i)
    p,q = next((i,j) for i,j in combinations(chords,2)
               if set(edges[i]).isdisjoint(edges[j]))
    a,b = {p,q},{q}
    if reverse:
        a,b = b,a
    job = numbered_carrier((edges,rows,a),(edges,rows,b),1,5153,degrees_expected=(3,5))
    return job


def row_totals():
    maxima = []
    for d in range(6):
        line = []
        for a in range(d+1):
            b = d-a
            single = [(i,0) for i in range(a)]
            double = [(i,0) for i in range(a,a+2*b)]
            sites,den,probs,alpha = rules(single,double)
            assert min(probs)*9>den and max(probs)*9<8*den
            line.append(alpha)
        assert max(line)==Fraction(d,5)
        maxima.append(line)
    assert maxima[-1]==[1,Fraction(91,99),Fraction(12294,14945),
                       Fraction(73,99),Fraction(157,245),Fraction(5,9)]
    print("five incident stars, by increasing number of two-edge stars",maxima[-1])
    # The 13-point incidence graph has six stars per hub, all with distinct other neighbors.
    raw = steiner(0)
    adj = {v:[u for u,b in raw if b==v] for v in range(13,39)}
    other = [k for row in adj.values() if 0 in row for k in row if k!=0]
    assert len(set(other))==len(other)==12
    p = [Fraction(3,2)**(j-6) for j in range(13)]
    p = [t/(1+t) for t in p]
    assert 12*max(b-a for a,b in zip(p,p[1:]))==Fraction(6,5)
    expect_error(lambda:rules([],[(v,0) for v in other]),"supercritical")


def signed_multiplicities():
    """Allow every identification of ten uses, even unrealizable stars."""
    def partitions(total,least=1):
        if not total:
            yield ()
        for m in range(least,total+1):
            for rest in partitions(total-m,m):
                yield (m,)+rest
    trials = tight = 0
    for mult in partitions(10):
        # Complement each neighbor separately. Order equal-sized groups as listed.
        for neg in product(*(range(m//2+1) for m in mult)):
            double = [(i,int(j<k)) for i,(m,k) in enumerate(zip(mult,neg,strict=True))
                      for j in range(m)]
            alpha = rules([],double)[-1]
            if alpha==1:
                assert not any(neg) and max(mult)<=2
                tight += 1
            else:
                assert alpha<=1-Fraction(1,130)
            trials += 1
    assert (trials,tight)==(382,6)
    print("signed multiplicity lists, unit rows",trials,tight)


def uniform_event():
    prob = [Fraction(3,2)**(j-5) for j in range(11)]
    prob = [t/(1+t) for t in prob]
    change = [b-a for a,b in zip(prob,prob[1:])]
    assert max(change)==Fraction(1,10)
    assert [j for j,v in enumerate(change) if v==max(change)]==[4,5]
    assert max(v for v in change if v<max(change))==Fraction(6,65)
    gap = Fraction(1,130)
    assert gap==max(change)-Fraction(6,65)
    witness = Counter()
    # Equality rows have multiplicities one or two. Two neighbors are updated first.
    for d in range(5,11):
        mult = [1]*(2*d-10)+[2]*(10-d)
        assert len(mult)==d and sum(mult)==10
        order_chance = Fraction(d-2,d*(d+1))
        assert order_chance>=Fraction(4,55)
        for i,j in combinations(range(d),2):
            fresh = mult[i]+mult[j]
            rest = [x for t,x in enumerate(mult) if t not in (i,j)]
            for status in product((0,1,2),repeat=d-2):
                unknown = sum(t for t,z in zip(rest,status) if z==2)
                if not unknown:
                    continue
                fixed = sum(t for t,z in zip(rest,status) if z==1)
                best = min(prob[k+unknown]-prob[k] for k in (fixed,fixed+fresh))
                assert best<=Fraction(unknown,10)-gap
                witness[d] += 1
    assert Fraction(4,55)*Fraction(1,2)*Fraction(1,81)*gap==Fraction(1,289575)
    print("uncertain status patterns after two forced resets",dict(witness),sum(witness.values()))


def marginal_mass(s,factors,kernel):
    # Sum actual local colors independently of the odds-table implementation.
    totals = []
    index = {u:i for i,u in enumerate(kernel.left)}
    rows = {v:[] for v in s.low}
    for a,b,t in factors:
        if a not in rows:
            a,b = b,a
        rows[a].append((index[b],t))
    for x in range(1<<len(index)):
        mass = 1
        for row in rows.values():
            agree = sum(((x>>j)&1)==t for j,t in row)
            mass *= (1<<agree)+(1<<(len(row)-agree))
        totals.append(mass)
    for u,(sites,den,nums,alpha) in kernel.rules.items():
        flag = 1<<index[u]
        slots = [index[v] for v in sites]
        for x,w in enumerate(totals):
            if x & flag:
                continue
            code = sum((x>>j&1)<<k for k,j in enumerate(slots))
            b = totals[x|flag]
            assert (w+b)*nums[code]==den*b
    return sum(totals)


def run():
    jobs = [system(r) for r in (False,True)]
    assert [scope for scope,b in jobs[0].rows]==[scope for scope,b in jobs[1].rows]
    assert sum(a!=b for a,b in zip(*(job.rows for job in jobs),strict=True))==1
    masses = []
    for flip,job in enumerate(jobs):
        law,old,logical,fiber = typed(job,0)
        ss = [SweepShore(law,x,logical) for x in (old,old^((1<<law.n)-1))]
        agreement = align(ss)
        assert agreement and agreement[1] is not None
        assert 3*ss[0].scale==ss[1].scale
        counts = []
        for s in ss:
            expect_error(lambda:HubShore(law,s.old,logical),"both ends")
            expect_error(lambda:CutShore(law,s.old,logical),"frustrated")
            assert (len(s.vertices),len(s.low),len(s.edges),s.h)==(32,20,60,31)
            full = sweep(s.vertices,s.low,s.factors)
            assert all(len(t[0])==10 and t[3]==1 for t in full.rules.values())
            total = marginal_mass(s,s.factors,full)
            g,r = divmod(total*s.scale,1<<61)
            assert r==0
            counts.append(g)
            for m in (0,24,45,59):
                prefix = s.factors[:m]
                k = Sweep(s.vertices,s.low,prefix)
                assert len(k.left)==12
                marginal_mass(s,prefix,k)
        masses.append(counts)
        work = CutWork()
        rng = Random(8125+flip)
        hits = 0
        for _ in range(40):
            x = signed_ground(ss,agreement,rng,work)
            assert assignment_syndrome(fiber.columns,x)==fiber.target
            hits += x&1
        print("old edges, measured spin equations, orientation, XOR, first hits, work",
              len(law.ends),len(logical),flip,Fraction(counts[0],sum(counts)),hits,work,flush=True)
    assert masses[0][0]*3==masses[1][1] and masses[0][1]==3*masses[1][0]


if __name__=="__main__":
    row_totals()
    signed_multiplicities()
    uniform_event()
    run()
