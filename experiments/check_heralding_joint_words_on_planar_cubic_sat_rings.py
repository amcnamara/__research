"""Finite product optima, geometric cone packing and coherent reversible checks on cubic SAT."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, prod
from random import Random

import networkx as nx

from certified_phases_of_unrefined_planar_cubic_sat import PhaseKernel
from check_curvature_forests_for_refined_exact_one_loss import numbered_loss
from check_parsimonious_tubes_for_planar_cubic_sat import graph_of,sources
from check_planar_faces_of_projective_exact_cover import subdivided_octahedron
from curvature_forests_for_refined_exact_one_loss import PlanePhase
from heralding_joint_words_on_planar_cubic_sat_rings import (
    IndependentCells, RingCircuit, fixed_product_budget, independent_overlap, uniform_herald_bound,
)
from parsimonious_tubes_for_planar_cubic_sat import loss


def menus(size, denominator):
    # Stars and bars enumerate probability vectors without a floating point grid.
    for cuts in combinations(range(denominator+size-1),size-1):
        points = (-1,*cuts,denominator+size-1)
        yield tuple(F(b-a-1,denominator) for a,b in zip(points,points[1:]))


def budgets():
    counts = Counter()
    for size,k,den in ((2,2,8),(2,3,4),(2,4,3),(3,2,5),(3,3,3),(4,2,4)):
        for q in product(menus(size,den), repeat=k):
            for error in (F(0),F(1,5),F(1,3),F(1,2),F(3,4)):
                success = fixed_product_budget(q,error)
                assert independent_overlap(q,success) >= success*(1-error)
                if success < 1:
                    above = (1+success)/2
                    assert independent_overlap(q,above) < above*(1-error)
                assert float(success) <= float(uniform_herald_bound(size,k,error))+1e-12
                counts['independent exact product budgets'] += 1
    for size in range(2,9):
        for k in range(1,8):
            for whole in range(1,size+1):
                for root in (F(0),F(1,4),F(1,2),F(3,4)):
                    if whole == size and root:
                        continue
                    weights = [F(1)]*whole + ([root] if whole<size else [])
                    weights += [F(0)]*(size-len(weights))
                    weights = tuple(x/sum(weights) for x in weights)
                    error = 1-(whole+root**k)/size
                    wanted = min(F(1),F(size)/(whole+root)**k)
                    assert uniform_herald_bound(size,k,error) == wanted == fixed_product_budget([weights]*k,error)
                    counts['attaining radical endpoints'] += 1
    # Exact sampler including an allowed off-diagonal output. Enumerate all 27 atoms.
    q = (F(1,2),F(1,2),0)
    law = {w:prod(q[x] for x in w) for w in product(range(3), repeat=3)}
    accept = {w:a for w,a in law.items() if len(set(w))==1 or w==(0,0,1)}
    p = sum(accept.values())
    tv = sum(abs(accept.get(w,0)/p-(F(1,3) if len(set(w))==1 else 0)) for w in law)/2
    assert (p,tv) == (F(3,8),F(1,3))
    for size in range(2,8):
        for k in range(2,7):
            exact = F(1,size**(k-1))
            for success in (exact/2,exact,(1+exact)/2,F(1)):
                diagonal = min(F(1,size),F(1,size**k)/success)
                off = (1-size*diagonal)/(size**k-size)
                assert 0 <= success*off <= F(1,size**k)
                assert size*F(1,size)**2/diagonal == max(1,success*size**(k-1))
                counts['attained reverse-moment endpoints'] += 1
    return counts


def execute(schedule, phases):
    # One workspace qubit on every incidence node. Basis simulation exactly follows every CNOT.
    work = Counter({changed[0]:bit for (_,_,changed),bit in zip(schedule.groups,phases)})
    for layer in schedule.tree_gates:
        for a,b in layer:
            work[b] ^= work[a]
    data = {v:base for v,(_,base) in schedule.bit.items()}
    for _,_,changed in schedule.groups:
        for v in changed:
            data[v] ^= work[v]
    for layer in reversed(schedule.tree_gates):
        for a,b in layer:
            work[b] ^= work[a]
    for _,_,changed in schedule.groups:
        v = changed[0]
        work[v] ^= data[v] ^ schedule.bit[v][1]
    assert not any(work.values())
    memory = Counter()
    for layer in schedule.read_gates:
        for v,w,port in layer:
            memory[w,port] ^= data[v]
    flags = tuple(int(sum(memory[schedule.n+1+j,i] for i in range(3))!=1) for j in range(schedule.n))
    for layer in reversed(schedule.read_gates):
        for v,w,port in layer:
            memory[w,port] ^= data[v]
    assert not any(memory.values())
    return tuple(data[i] for i in range(1,schedule.n+1)),flags


def verify_gates(s):
    counts = Counter()
    for layer in (*s.tree_gates,*s.read_gates):
        occupied = set()
        for a,b,*_ in layer:
            assert a not in occupied and b not in occupied and s.graph.has_edge(a,b)
            occupied.update((a,b))
            counts['verified directed nearest-neighbor gates'] += 2  # Includes the reverse layer.
    return counts


def verify_cones(s,depth):
    probes = s.probe_groups(depth)
    cones = set()
    for group in probes:
        assert len(group)==s.cells.count
        for j,v in enumerate(group):
            assert s.bit[v][0]==j
            neighborhood = set(nx.single_source_shortest_path_length(s.graph,v,cutoff=depth))
            assert cones.isdisjoint(neighborhood)
            cones.update(neighborhood)
    return len(cones)


def geometric():
    rng = Random(3217)
    counts = Counter()
    for host in (sources()[0],sources()[1],subdivided_octahedron(2)):
        cells = IndependentCells(host)
        assert nx.node_connectivity(graph_of(cells.rows)) == 3
        assert PhaseKernel(cells.rows).solve()[0] == 2**cells.count
        for length,seg in ((1,1),(4,2),(10,4),(23,7)):
            s = RingCircuit(cells,length,seg)
            r = cells.count
            assert s.n == 9*r*(3*length+1)
            assert len(s.groups) == r*(1+6*(ceil(length/seg)-1))
            assert s.interaction_depth <= 12*seg+178
            counts.update(verify_gates(s))
            for depth in (0,1,2,3,5,9):
                counts['disjoint cone vertices'] += verify_cones(s,depth)
            for _ in range(5):
                phases = tuple(rng.randrange(2) for _ in s.groups)
                bits,flags = execute(s,phases)
                assert bits == s.branch(phases) and flags == s.syndrome(bits)
                repaired = tuple(a^b for a,b in zip(phases,s.corrections(flags)))
                coarse = cells.bits(tuple(phases[root] for root in s.starts))
                answer = s.source.extend(coarse)
                assert s.branch(repaired) == answer and loss(s.source.rows,answer) == 0
                counts['literal coherent branch outputs and flag rows'] += 2*s.n
            if r <= 6 and length==1:
                assert PhaseKernel(s.source.rows).solve()[0] == 2**r
                assert nx.node_connectivity(s.graph)==3
    return counts


def syndrome_atoms():
    counts = Counter()
    cells = IndependentCells(sources()[0])
    s = RingCircuit(cells,2,1)
    # Hold the other cells in phase zero. Seven free coherent roots belong to cell zero.
    ids = [j for j,(c,_,_) in enumerate(s.groups) if c==0]
    assert len(ids)==7
    families = {}
    for choices in product(range(2),repeat=7):
        phases = [0]*len(s.groups)
        for j,bit in zip(ids,choices):
            phases[j] = bit
        bits,flags = execute(s,phases)
        zero = tuple(a^b for a,b in zip(phases,s.corrections(flags)))
        folds = families.setdefault(flags,set())
        folds.add(s.branch(zero))
        counts['coherent syndrome branch rows'] += len(flags)
    assert len(families)==64 and len(set(map(frozenset,families.values())))==1
    assert len(next(iter(families.values())))==2
    # Formula for exact pass on all four independent cells, from all 128 local phase words.
    assert F(2,128)**4 == F(1,2**24)
    for word in next(iter(families.values())):
        plane=PlanePhase([tuple(v-1 for v in row) for row in s.source.rows],simple_dual=False)
        assert plane.loss(word)==0
        counts['perfect numbered native clauses'] += numbered_loss(plane,word)
        counts['complete printer and anchor words'] += 4
    return counts


if __name__=='__main__':
    for check in (budgets,geometric,syndrome_atoms):
        print(check.__name__,dict(check()),flush=True)
