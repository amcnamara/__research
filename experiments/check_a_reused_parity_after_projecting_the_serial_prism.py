"""Replay signed accumulator activations on a general matching graph."""
from itertools import product
from collections import Counter
from types import SimpleNamespace
import networkx as nx

from check_mixed_fork_starts_on_merged_prism_guards import (
    OneSix,SignedGuard,SignedPaths,RestrictedCells,branch_slot,compile_program,
    data,find,representative,switched,transpose)
from recovering_mixed_fork_starts_from_a_merged_prism_guard import (
    Outside,force_rows,satisfied)
from a_reused_parity_on_merged_serial_prism_choices import (
    ParityMarker,solve,short_support)
from learning_nonplanar_pfaffian_signs_only_on_the_measured_prism_sector import (
    learn_sector, crossings)
from conditional_implication_moments import solve_gf2
from random import Random
from fractions import Fraction
from tripartite_prism_groups_on_a_cubic_torus import signs
from signed_exact_one_choices_at_the_merged_prism_marker import either
from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard


def host26():
    G=nx.disjoint_union(nx.petersen_graph(),nx.complete_bipartite_graph(3,3))
    G.remove_edge(0,5)
    G.remove_edge(10,13)
    G.add_edges_from([(10,16),(16,17),(17,13),(0,16),(5,17)])
    return G


def rim(G):
    return [tuple(sorted((v,(v+1)%5))) for v in range(5)]


def matching_words(G):
    if not G:
        yield ()
        return
    x=min(G,key=lambda u:G.degree(u))
    for y in G[x]:
        H=G.copy()
        H.remove_nodes_from((x,y))
        for M in matching_words(H):
            yield M+(tuple(sorted((x,y))),)


def new(G,turn,mark,stage="direct"):
    edges=sorted(map(tuple,map(sorted,G.edges)))
    ix={e:i for i,e in enumerate(edges,1)}
    def bit(e):
        return (-1 if e==mark[0] else 1)*ix[e]
    rows=[]
    for u in sorted(G):
        ends=[bit(e) for e in edges if u in e]
        rows.extend(tuple(-x if b else x for x,b in zip(ends,word))
                    for word in product(range(2),repeat=3) if sum(word)!=1)
    assert len(mark)>=2
    if stage=="switched":
        a,b,c,d,e=map(bit,mark)
        h=len(edges)+1
        rows.extend(signs((a,b,h),0))
        rows.extend(signs((h,c,h+1),0))
        rows.extend(signs((h+1,d,e),turn))
        g=switched(len(edges)+2,rows)
        y=g.positions[g.routes.branches[len(edges)+2][1]]+1
        return g,y
    aux=len(edges)
    cur=bit(mark[0])
    for j,e in enumerate(mark[1:]):
        aux+=1
        rows.extend(signs((cur,bit(e),aux),turn if j==len(mark)-2 else 0))
        cur=aux
    if stage=="projected":
        return [tuple(x for x in row if x!=aux) for row in rows if -aux not in row]
    assert stage=="direct"
    g=SixGuard.compile(aux,rows)
    y=g.positions[g.routes.branches[aux-1][1]]+1
    return g,y



def compare_sign(G,labels):
    edges=sorted((min(x,y),max(x,y)) for x,y in G.edges)
    marks=[int(e in labels) for e in edges]
    data={0:[],1:[]}
    for word in matching_words(G):
        truth = sum(1<<i for i,e in enumerate(edges) if e in word)
        value = sum((truth&t)==t for t in crossings(edges))%2
        data[sum(e in labels for e in word)%2].append((truth|(1<<len(edges)),value))
    for bit,rows in data.items():
        fit=learn_sector(len(G),edges,marks,bit,1,Fraction(1,256),Random(64))
        print("sign",bit,len(rows),solve_gf2(rows),fit)
        assert (fit is None)==(solve_gf2(rows) is None)==bool(rows)


def family(s):
    assert s>=3
    def vertex(i,j,b):
        return 2*((i%s)*s+j%s)+b
    G=nx.Graph()
    h=2*s*s
    labels=[]
    for i,j in product(range(s),repeat=2):
        u,v=vertex(i,j,0),vertex(i,j,1)
        G.add_edges_from([(u,vertex(i+1,j,1)),(u,vertex(i,j+1,1))])
        if (i,j)==(0,0):
            G.add_edges_from((h+x,h+y) for x,y in nx.complete_bipartite_graph(3,3).edges
                             if (x,y)!=(0,3))
            G.add_edges_from([(h,h+6),(h+6,h+7),(h+7,h+3),(u,h+6),(v,h+7)])
            h+=8
        else:
            G.add_edges_from((h+x,h+y) for x,y in nx.petersen_graph().edges
                             if (x,y)!=(0,5))
            G.add_edges_from([(u,h),(v,h+5)])
            labels.extend((h+x,h+y) for x,y in rim(G))
            h+=10
    assert set(dict(G.degree()).values())=={3}
    return G,labels


def terminal(rows):
    scopes={}
    for c in rows:
        key=tuple(sorted(map(abs,c)))
        word=tuple(int(-x in c) for x in key)
        scopes.setdefault(key,set()).add(word)
    return scopes


def growth():
    for s in (3,5,8):
        G,labels=family(s)
        assert len(labels)==5*(s*s-1) and not nx.check_planarity(G)[0]
        for bit in (0,1):
            scopes=terminal(new(G,bit,labels,stage="projected"))
            stats={}
            z=solve(scopes,stats)
            assert (z is not None)==(bit==0)
            assert len(stats["shores"])==s*s-1
            H=stats["gate"].graph
            eff,rhs=stats["parity"]
            assert len(eff)==len(labels) and rhs==bit
            try:
                short_support(H,eff,rhs)
            except Outside:
                pass
            else:
                raise AssertionError("too few marked edges")
            if z is not None:
                assert all(tuple(z[u] for u in scope) not in bad for scope,bad in scopes.items())
            print("grouped, vertices, label count, bit, removed, acquired",
                  len(scopes),len(H),len(eff),rhs,len(stats["shores"]),z is not None,flush=True)


def finite():
    G=host26()
    words=list(matching_words(G))
    labels=rim(G)
    assert len(words)==32 and Counter(sum(e in w for e in labels)
                                       for w in words)=={2:28,0:4}
    assert len(set().union(*words))==27
    for stage,expected in (("direct",750),("switched",1979)):
        for bit in (0,1):
            g,y=new(G,bit,labels,stage)
            p=SignedPaths(g.clauses)
            rule=RestrictedCells(p,({y:1},))
            assert len(rule.cells)==1 and rule.constants==1
            assert rule.acquire() is None
            try:
                find(rule,either)
            except Outside:
                pass
            else:
                raise AssertionError("earlier entry already decides this input")
            first,(stats,)=find(rule,solve)
            assert bool(first)==(bit==0)
            H=stats["gate"].graph
            tags,rhs=stats["parity"]
            assert not nx.check_planarity(H)[0]
            assert len(tags)==5 and rhs==bit
            assert sorted(dict(nx.Graph(list(tags)).degree()).values())==[2]*5
            assert stats["projected_equation"][1]==1-bit
            assert len(stats["shores"])==1
            if stage=="direct" and not bit:
                compare_sign(H,tags)
            if first:
                n=rule.mass(*first).bit_length()
                assert n==expected
                w=representative(rule,first)
                assert w[y-1] and satisfied(g.clauses,dict(enumerate(w,1)))
                g.decode(w)
            else:
                n=0
            print("test, primaries, pin, rhs, labels, credit bits",
                  stage,g.N,y,rhs,sorted(tags),n,flush=True)

    # A new moving label permits both targets.
    for bit in (0,1):
        mark=labels+[(1,6)]
        scopes=terminal(new(G,bit,mark,stage="projected"))
        stats={}
        word=solve(scopes,stats)
        assert all(tuple(word[x] for x in scope) not in bad for scope,bad in scopes.items())
        assert stats["shores"]==[]
        assert word[sorted(map(tuple,map(sorted,G.edges))).index((1,6))+1]==bit
    print("free parity bit lifts both ways",flush=True)


def print_test(inv,ok):
    import gc
    from numbered_comparison_runs_at_the_coupled_coloring_guard import (
        Layout,read_program,verify_program_return)
    G=host26()
    g,y=new(G,1-int(ok),rim(G))
    program=compile_program(g.N,g.clauses,inv)
    print("program",program.m,flush=True)
    source=data(SimpleNamespace(program=program))
    guard=SignedGuard(source,allow_rail_first=True)
    slot=branch_slot(guard,y,inv)
    edited=transpose(program,source.marker,slot)
    del program,guard,source,g
    gc.collect()
    layout=Layout(edited.m)
    def visible():
        import numpy as np
        rng = np.random.default_rng(809789)
        for block in layout.program_runs(edited):
            a = block[rng.permutation(len(block))]
            a[::2,:2] = a[::2,1::-1].copy()
            yield a
    local,taps=layout.local(inv)
    print("layout",layout.n,30*layout.links+len(local),taps,slot,flush=True)
    received=read_program(layout.n,visible(),local[::-1],taps[::-1])
    assert received==edited
    del edited
    marker=ParityMarker(SimpleNamespace(edit=OneSix(received)))
    assert marker.rule.acquire() is None
    assert bool(marker.credit)==ok and marker.rule.constants==1
    assert marker.patterns==({3208:1},)
    assert marker.stats[0]["parity"][1]==int(not ok)
    if ok:
        assert marker.credit.bit_length()==750
        sel=marker.nonconstant()
        assert marker.rec.edit.accepts(sel)
        print("credit",marker.credit,flush=True)
    else:
        assert marker.first is None
        # The accepted all-one primary constant still has its own marked lift.
        gg=marker.g
        fixed=force_rows(gg,[(gg.mark,1^inv),*((x,1) for x in gg.primary)])
        assert fixed.keys()==gg.names and all(sum(fixed[x] for x in r)==1 for r in gg.rows)
        sel=gg.lift({x for x,v in fixed.items() if v})
        print("only the constant on the marked side",flush=True)
    assert marker.rec.edit.accepts(sel)
    assert verify_program_return(received,sel,True)==(0,1)
    print("return",0,1,flush=True)


if __name__=="__main__":
    from sys import argv
    if len(argv)==1:
        finite()
        growth()
    else:
        assert len(argv)==4 and argv[1]=="--printed" and set(argv[2:])<={"0","1"}
        print_test(bool(int(argv[2])),bool(int(argv[3])))
