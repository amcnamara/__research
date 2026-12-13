"""Finite checks of the two registered comparisons on the same numbered guards."""

from collections import Counter
from hashlib import sha256
from itertools import product

import networkx as nx
import numpy as np

from classical_selector_comparisons_on_coupled_flows import SelectorSystem,WeightedSelectors
from cographic_local_normals import expand_vertex
from coupled_flows_from_the_numbered_prism_marker import CoupledGuard,GuardTables,cube
from intersecting_signed_attachments_on_the_same_three_guard_selectors import Joint
from numbered_comparison_runs_at_the_coupled_coloring_guard import (
    Layout,acquire,check_small,compile_program,permuted,read,verify_return)
from tripartite_prism_groups_on_a_cubic_torus import affine,signs,build


def compile_graph(v,edges):
    m = len(edges)
    n,f = build(2*m,[c for x in range(v) for t in (0,m)
                    for c in signs(tuple(t+j for j,e in enumerate(edges,1) if x in e),0)])
    return n,f+tuple((j,j+m) for j in range(1,m+1))


def hosts():
    g = nx.cycle_graph(10)
    g.add_edges_from((i,i+5) for i in range(5))
    for h in (g,nx.petersen_graph()):
        v,e = expand_vertex(10,sorted(h.edges()),0)
        yield v,e


def controls():
    n,r = affine(5,[((1,2,3),1),((3,4,5),0)])
    yield n,r+((1,4),),None
    for (v,edges),num in zip(hosts(),(36,0),strict=True):
        yield (*compile_graph(v,edges),num)


def mixed(reader,s):
    assert (reader.n,len(reader.clauses))==(99,312)
    try:
        Joint(reader.clauses)
    except ValueError as e:
        assert "no verified intersection" in str(e)
    else:
        raise AssertionError("expected signed intersection refusal")
    q = WeightedSelectors(s)
    t = WeightedSelectors(s,bond=True)
    assert s.density()==(3,2,3) and s.network.ranks==(1,) and s.core.free_radical_bits==1
    expected = {tuple(w.values()):reader.weight(w) for w in cube(reader.public) if reader.weight(w)}
    assert Counter(expected.values())=={378129066084:3,1443765525048:2,5512559277456:1}
    assert s.count==6 and q.total==t.total==9534477525804
    assert len(t.prefixes)==15
    leaves = [p for p,w in t.prefixes if w is not None and len(p)==3]
    for prefix,word in t.prefixes:
        assert (word is not None)==any(p[:len(prefix)]==prefix for p in leaves)
        if word:
            assert reader.weight(word)
    for sampler in (q,t):
        assert {tuple(w.values()):mass for mass,w in sampler.blocks}==expected
        index = 0
        for mass,w in sampler.blocks:
            assert sampler.primary(index)==reader.complete(w)
            index += mass
            assert sampler.primary(index-1)==reader.complete(w,mass-1)
    return q


def coupled(reader,s,num):
    assert (reader.n,len(reader.clauses))==(904,2940)
    assert reader.unit==55902**24 and s.density()==(54,14,39)
    net = s.network
    assert s.dimension==14 and net.width==0 and net.ranks==(18,)
    assert len(net.inputs[0])==14 and s.count==num
    assert sum(not s.failure(z) for z in range(1<<s.dimension))==num
    assert nx.edge_connectivity(reader.graph)==3
    q = WeightedSelectors(s)
    assert q.total==num*reader.unit
    return q


def physical(n,f,num,inv):
    prog = compile_program(n,f,inv)
    layout = Layout(prog.m)
    rec = acquire(prog)
    assert (rec.marker,rec.inverted)==(1-int(inv),inv)
    reader = (GuardTables if num is None else CoupledGuard)(rec)
    assert Counter(tuple(sorted(c)) for c in reader.clauses)==Counter(tuple(sorted(c)) for c in f)
    s = SelectorSystem(reader)
    q = mixed(reader,s) if num is None else coupled(reader,s,num)
    if num is not None:
        assert prog.m==470988
        # Compare the literal labelled input with the independent 84878e15 replay.
        digest = sha256(np.asarray(rec.triples,dtype="<i4").tobytes()).hexdigest()
        assert digest==("f82ac77f672e446c1cf6bda866b2505b36bf72005e62cebb617df0c0c13ac73d"
                        if num else "3f78b4123dad2cafb3a0028a115540a7b4b1df74502d4a1309b5f97eae3a58dd")
    for index in sorted({q.total,0,max(0,q.total-1)}):
        sel = q.selection(index)
        assert ((rec.marker in sel)^inv)==(index!=q.total)
        if index in (0,q.total):
            assert verify_return(prog,sel,index!=q.total)==(0,int(index!=q.total))
    v,u = layout.v,layout.links
    n0 = layout.n
    powers = 29*(n0-u)-14+v,3+layout.spare,7*(2*n0+31)+v-(n0-u)
    if num is not None:
        assert powers==(4183788536,6,2115208315)
    print("primary, inverted, service, bundles, pairs, taps, powers, selector count, mass bits",
          n,inv,prog.m,n0,30*u+14,layout.local(inv)[1],powers,s.count,q.total.bit_length(),flush=True)

def tamper():
    from linear_positive_triples_on_a_programmable_prism import Program
    p = Program(tuple((j+6)%18 for j in range(18)))
    layout = Layout(6)
    local,tap = layout.local(False)
    rng = np.random.default_rng(181)
    runs = np.concatenate(list(permuted(layout,p)))
    rng.shuffle(runs)
    assert read(layout.n,[runs],local,tap)==p
    altered = list(local)
    altered[8] = (*local[8][:2],1)
    for mode in range(4):
        bad = runs.copy()
        if mode==0:
            bad[0] = bad[2]
        if mode==1:
            bad[3,2] ^= 1
        try:
            read(layout.n,[bad],altered if mode==2 else local,tap[::-1] if mode!=3 else (1,tap[1]))
        except ValueError:
            continue
        raise AssertionError("missed damaged measurement")
    print("all four altered comparisons rejected",flush=True)

if __name__=="__main__":
    from pinned_flow_directions_on_reduced_coupled_guards import pins,growing
    check_small()
    tamper()
    pins(compile_graph)
    growing(compile_graph)
    for (n,f,num),inv in product(controls(),(False,True)):
        physical(n,f,num,inv)
