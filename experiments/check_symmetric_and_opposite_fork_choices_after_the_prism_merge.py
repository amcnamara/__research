"""The paired obstruction has balanced parity and no bridge in either graph."""
from itertools import product
from collections import Counter
from types import SimpleNamespace

import networkx as nx

from check_mixed_fork_starts_on_merged_prism_guards import (
    OneSix,SignedGuard,SignedPaths,RestrictedCells,branch_slot,
    compile_program,data,find,representative,switched,transpose)
from recovering_mixed_fork_starts_from_a_merged_prism_guard import (
    Outside,force_rows,satisfied)
from signed_exact_one_choices_at_the_merged_prism_marker import (
    MatchingMarker,either)
from signed_prism_ports_as_general_perfect_matchings import exact_count


def host(s):
    if not s:
        return nx.complete_graph(4)
    assert s>=3
    G=nx.Graph()
    def v(i,j,b):
        return 2*((i%s)*s+j%s)+b
    for i,j in product(range(s),repeat=2):
        for dx,dy in ((0,0),(1,0),(0,1)):
            G.add_edge(v(i,j,0),v(i+dx,j+dy,1))
    # Expand one edge-disjoint matched vertex into a triangle.
    last=len(G)-1
    new=tuple(range(last,last+3))
    nbrs=sorted(G[last])
    G.remove_node(last)
    nx.add_cycle(G,new)
    G.add_edges_from(zip(nbrs,new,strict=True))
    return G


def paired(s,ok):
    G=host(s)
    names=sorted(G[0])
    assert names[0]==1
    j=len(G)
    S=list(range(j,j+5))
    G.remove_node(0)
    changes=set()
    for i in S[:2]:
        for t in S[2:]:
            G.add_edge(i,t)
            changes.add((i,t))
    G.add_edges_from(zip(names,S[2:],strict=True))
    if ok:
        changes.remove((j,j+2))
        changes.add((1,min(x for x in G[1] if x<j)))
    return G,changes


def instance(G,changes):
    edges=sorted(map(tuple,map(sorted,G.edges)))
    assert set(changes)<=set(edges)
    rows=[]
    for u in sorted(G):
        ends=[-j if u==edge[0] and edge in changes else j
              for j,edge in enumerate(edges,1) if u in edge]
        assert len(ends)==3
        rows.extend(tuple(-x if bit else x for x,bit in zip(ends,word))
                     for word in product((0,1),repeat=3) if sum(word)!=1)
    g=switched(len(edges),rows)
    y=g.positions[g.routes.branches[len(edges)][1]]+1
    return g,y


def signed(G,changes):
    g,y=instance(G,changes)
    p=SignedPaths(g.clauses)
    rule=RestrictedCells(p,({y:1},))
    assert rule.acquire() is None
    try:
        find(rule)
    except Outside as e:
        assert "nonaffine" in str(e)
    else:
        raise AssertionError("earlier solver covers this input")
    first,(stats,)=find(rule,either)
    gate=stats["gate"]
    assert len(stats["projected"])==5*len(G)
    assert len(gate.ends)==G.number_of_edges()
    assert sum(a!=b for (_,a),(_,b) in gate.ends.values())==len(changes)
    if first is not None:
        mass=rule.mass(*first)
        w=representative(rule,first)
        assert w[y-1]==1 and satisfied(g.clauses,dict(enumerate(w,1)))
        assert not g.decode(w)[G.number_of_edges()]
    else:
        mass=0
    print("primaries, forks, rows, sign disagreements, deficiency, mass bits",
          g.N,len(rule.search.pins),len(stats["projected"]),len(changes),
          stats["deficiency"],mass.bit_length(),flush=True)
    return first,gate,mass


def signed_tests():
    for changes in (set(),{(0,1)},{(0,1),(1,2)}):
        G=nx.complete_graph(4)
        first,gate,_=signed(G,changes)
        assert bool(first)==(len(changes)!=1)
    for s in (0,3):
        for ok in (True,False):
            G,changes=paired(s,ok)
            first,gate,mass=signed(G,changes)
            assert bool(first)==ok
            H=gate.graph
            assert nx.is_connected(H) and not nx.has_bridges(H)
            assert not nx.is_bipartite(H)
            assert len(H)==len(G)+3*len(changes)
            if not s:
                assert exact_count(H)==(4 if ok else 0)
            assert len([v for v in H if H.degree(v)==2])==18
            assert len([v for v in H if H.degree(v)==3])==len(G)
            if not ok:
                ends=Counter(v for data in gate.ends.values()
                                if data[0][1]!=data[1][1] for v,t in data)
                assert len(ends)==5
                U=H.subgraph(set(H)-set(ends))
                assert sum(len(c)%2 for c in nx.connected_components(U))==7
            print("vertices, taps, count on first pair",len(H),len(gate.ends),
                  "-" if s else exact_count(H),flush=True)


def pin_tests():
    """The projection stage is independent of the terminal decision procedure."""
    from random import Random
    from z3 import Bool, Not, Or, Solver, sat, unsat
    from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard

    def small(by_scope,stats):
        names=sorted(set().union(*by_scope))
        for bits in product(range(2),repeat=len(names)):
            w=dict(zip(names,bits))
            if all(tuple(w[x] for x in row) not in bad for row,bad in by_scope.items()):
                return w
        return None

    rng=Random(7331)
    counts=Counter()
    for n in (1,2,3,4):
        for i in range(6):
            old=[tuple(rng.choice((-1,1))*rng.randint(1,n)
                       for k in range(1+j%3)) for j in range(1+i)]
            g=SixGuard.compile(n,old)
            labels=list(range(1,g.N+1))
            rng.shuffle(labels)
            def rename(t):
                return labels[abs(t)-1]*(1 if t>0 else -1)
            rows=[tuple(map(rename,c)) for c in g.clauses]
            rng.shuffle(rows)
            p=SignedPaths(tuple(rows))
            oracle=Solver()
            variables=[None]+[Bool("q%d"%v) for v in sorted(p.names)]
            def lit(x):
                return variables[x] if x>0 else Not(variables[-x])
            oracle.add(variables[labels[0]],Not(variables[labels[1]]))
            for c in rows:
                oracle.add(Or(*map(lit,c)))
            V=sorted(p.core)
            pools=sorted(set().union(*p.pools))
            for j in range(91):
                size=j%7
                choices=(V,pools,labels)[j%3]
                pin={x:rng.randint(0,1) for x in rng.sample(choices,size)}
                result=oracle.check(*(lit(x if b else -x) for x,b in pin.items()))
                assert result in (sat,unsat)
                rule=RestrictedCells(p,(pin,))
                first,stats=find(rule,small)
                assert (first is not None)==(result==sat)
                counts[size,bool(first)] += 1
                if first is not None:
                    word=representative(rule,first)
                    assert satisfied(rows,dict(enumerate(word,1)))
                    assert all(word[x-1]==b for x,b in pin.items())
                    assert rule.mass(*first)>0
    print("pinned signed comparisons",sum(counts.values()),sorted(counts.items()),flush=True)


def print_test(inv,ok):
    import gc
    from numbered_comparison_runs_at_the_coupled_coloring_guard import (
        Layout,permuted,read_program,verify_program_return)
    G=nx.complete_graph(4)
    g,y=instance(G,set() if ok else {(0,1)})
    program=compile_program(g.N,g.clauses,inv)
    print("program",program.m,flush=True)
    source=data(SimpleNamespace(program=program))
    guard=SignedGuard(source,allow_rail_first=True)
    slot=branch_slot(guard,y,inv)
    edited=transpose(program,source.marker,slot)
    del program,guard,source,g
    gc.collect()
    class EditedLayout(Layout):
        runs = Layout.program_runs
    layout=EditedLayout(edited.m)
    local,taps=layout.local(inv)
    print("layout",layout.n,30*layout.links+len(local),taps,slot,flush=True)
    received=read_program(layout.n,permuted(layout,edited),local[::-1],taps[::-1])
    assert received==edited
    del edited
    marker=MatchingMarker(SimpleNamespace(edit=OneSix(received)))
    assert marker.rule.acquire() is None
    assert bool(marker.credit)==ok and marker.rule.constants==1
    if ok:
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
        signed_tests()
        pin_tests()
    else:
        assert len(argv)==4 and argv[1]=="--printed" and set(argv[2:])<={"0","1"}
        print_test(bool(int(argv[2])),bool(int(argv[3])))
