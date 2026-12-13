"""One absent vector in a full-dimensional joint matching projection."""
from random import Random
from fractions import Fraction as F

from joint_choice_parities_on_a_merged_serial_prism import (
    Sector, cases, OneSidedFloor, restricted_weights)
from a_reused_parity_on_merged_serial_prism_choices import Outside, solve
from learning_nonplanar_pfaffian_signs_only_on_the_measured_prism_sector import (
    learn_sector, crossings)
from conditional_implication_moments import solve_gf2
from itertools import product
from collections import Counter
import networkx as nx
from check_a_reused_parity_after_projecting_the_serial_prism import (
    SixGuard,terminal,SignedPaths,RestrictedCells,matching_words,signs,
    find,representative,satisfied)
from a_reused_parity_on_merged_serial_prism_choices import edge


def printed(k,t,target):
    """A ring of k-1 opened Petersen pieces followed by a subdivided K3,3."""
    assert k>=2 and t>=2
    G=nx.Graph()
    E=[]
    for j in range(k-1):
        d=len(G)
        P=nx.petersen_graph()
        P.remove_edge(0,5)
        G=nx.disjoint_union(G,P)
        E.append((d,d+5))
    d=len(G)
    B=nx.complete_bipartite_graph(3,3)
    B.remove_edge(0,3)
    B.add_edges_from(((0,6),(6,7),(7,3)))
    G=nx.disjoint_union(G,B)
    E.append((d+6,d+7))
    for i,(a,b) in enumerate(E):
        G.add_edge(E[i-1][1],a)
    marked=[[] for _ in range(k)]
    opp=set()
    for j,(a,_) in enumerate(E[:-1]):
        for bit,b in [(j,a+1),(j+1,a+4)]:
            G.remove_edge(a,b)
            u=a
            for _ in range(t):
                i=len(G)
                G.add_edges_from(((u,i),(i,i+2),(i,i+3),(i+1,i+2),(i+1,i+3),(i+2,i+3)))
                if u==a:
                    opp.add((u,i))
                marked[bit].append((i,i+2))
                u=i+1
            G.add_edge(b,u)
            opp.add((b,u))
    assert set(dict(G.degree()).values())=={3}
    indexes={e:i for i,e in enumerate(sorted(edge(*e) for e in G.edges),1)}
    restore={m[0] for m in marked}
    def term(u,v):
        pair=edge(u,v)
        return (-1 if ((u,v) in opp) ^ (pair in restore) else 1)*indexes[pair]
    rows=[]
    for u in G:
        terms=[term(u,v) for v in sorted(G[u])]
        rows.extend(tuple(-x if b else x for x,b in zip(terms,w))
                    for w in product(range(2),repeat=3) if sum(w)!=1)
    n=len(indexes)
    for j,group in enumerate(marked):
        parts=[term(*e) for e in group]
        if j+1==k:
            n+=1
            parts.append(n)
            output=n
        while len(parts)>3:
            n+=1
            rows.extend(signs((*parts[:2],n),0))
            parts=[n]+parts[2:]
        b=target>>j&1
        if len(parts)==3:
            rows.extend(signs(tuple(parts),b))
        else:
            a,u=parts
            rows.extend(((a,-u),(-a,u)) if not b else ((a,u),(-a,-u)))
    return rows,n,output

def projected(k,t,b):
    rows,n,y=printed(k,t,b)
    return terminal([tuple(x for x in row if x!=y) for row in rows if -y not in row])


def histogram(s):
    edges=sorted(s.tags)
    labels=[s.tags[e] for e in edges]
    n=len(s.gate.graph)
    crossing=crossings(edges)
    out=Counter()
    rows=[]
    active=set()
    for M in matching_words(s.gate.graph):
        active.update(M)
        vec=sum(1<<j for j,e in enumerate(edges) if e in M)
        b=0
        for e in M: b ^= s.tags[e]
        out[b]+=1
        if b==s.target:
            rows.append((vec*2+1,sum(c&vec==c for c in crossing)%2))
    assert set(edges)==active and nx.is_connected(s.gate.graph)
    assert not nx.check_planarity(s.gate.graph)[0]
    if rows:
        assert solve_gf2(rows) is None
        assert learn_sector(n,edges,labels,s.target,s.rank,F(1,1<<12),Random(680)) is None
    return out


def signed():
    for target in (1,3):
        rows,n,z=printed(2,2,target)
        g=SixGuard.compile(n,rows)
        y=g.positions[g.routes.branches[z-1][1]]+1
        rule=RestrictedCells(SignedPaths(g.clauses),({y:1},))
        assert (g.N,y,len(rule.cells),rule.constants)==(11045,5296,1,1)
        assert rule.acquire() is None
        try:
            find(rule,solve)
        except Outside:
            pass
        else:
            raise AssertionError("expected rank-one guard to decline")
        (s,)=cases(rule)
        assert s.rank==s.raw_rank==2 and s.target==target
        h=histogram(s)
        assert h=={0:56,1:24,2:24}
        for i in (1,2,3):
            assert {(b&i).bit_count()%2 for b in h}=={0,1}
        rng=Random(123)
        assert not s.trial(type("Zeros",(),{"getrandbits":lambda self,k:0})())
        passed=sum(s.trial(rng) for _ in range(32))
        assert bool(passed)==(target==1)
        first,_=find(rule,lambda by,st:Sector(by).try_word(Random(345)))
        assert bool(first)==(target==1)
        weight=0
        if first:
            w=representative(rule,first)
            assert w[y-1] and satisfied(g.clauses,dict(enumerate(w,1)))
            g.decode(w)
            weight=rule.mass(*first)
            assert weight>=rule.advance
            f=OneSidedFloor(rule,s.trial)
            assert f.draw(Random(10)) in (0,1)
        print("signed",target,h,"hits",passed,"credit bits",weight.bit_length(),
              "advance bits",rule.advance.bit_length(),flush=True)


def growth():
    rng=Random(4318)
    for k,t in ((2,2),(3,2),(4,3),(5,2)):
        for b in ((1<<k)-2,(1<<k)-1):
            by=projected(k,t,b)
            s=Sector(by)
            assert (s.rank,s.raw_rank,s.target)==(k,k,b)
            assert sum(x>0 for x in s.tags.values())==2*t*(k-1)
            hit=s.trial(rng)
            assert hit==(b%2==0)
            if k<=3:
                w=s.try_word(rng)
                assert bool(w)==hit
                if w: assert all(tuple(w[i] for i in scope) not in bad
                                 for scope,bad in by.items())
            print(k,t,b,len(s.gate.graph),hit,flush=True)

def exact_law():
    trials=0
    for c in range(3):
        for n in (4,12,120):
            for b in (F(0),F(1,16),F(1,63)):
                D=1 if n==4 else 7
                w=[D,1,2,6]
                T=1+c+D
                beta=F(1,1<<(n+2))
                A=F(1,1+c)
                lo=beta*A
                normal=F(1)
                last=1-beta
                for h in [0,*w]:
                    T+=h
                    now=F(1,T)-lo
                    assert 0<now<=last
                    normal*=now/last
                    last=now
                shifted=(1-b**(n+2))*(1-beta)/(1-beta*(2*b)**(n+2))
                assert shifted==1-beta
                assert (1-shifted)*A+shifted*normal==F(1,T)
                trials+=1
    print("exact shifted returns",trials,flush=True)


def numbered():
    import gc
    import numpy as np
    from types import SimpleNamespace
    from numbered_comparison_runs_at_the_coupled_coloring_guard import (
        Layout, read_program, verify_program_return, compile_program)
    from check_a_reused_parity_after_projecting_the_serial_prism import (
        SignedGuard, data, branch_slot, transpose, OneSix)
    from joint_choice_parities_on_a_merged_serial_prism import RankedPair
    from recovering_mixed_fork_starts_from_a_merged_prism_guard import force_rows
    rows,n,z=printed(2,2,1)
    g=SixGuard.compile(n,rows)
    y=g.positions[g.routes.branches[z-1][1]]+1
    program=compile_program(g.N,g.clauses,False)
    print("program",program.m,flush=True)
    source=data(SimpleNamespace(program=program))
    guard=SignedGuard(source,allow_rail_first=True)
    slot=branch_slot(guard,y,False)
    edited=transpose(program,source.marker,slot)
    del program,guard,source,g
    gc.collect()
    layout=Layout(edited.m)
    def visible():
        rng=np.random.default_rng(97021)
        for block in layout.program_runs(edited):
            a=block[rng.permutation(len(block))]
            a[::2,:2]=a[::2,1::-1].copy()
            yield a
    local,taps=layout.local(False)
    print("logical, comparisons, taps, slot",layout.n,30*layout.links+len(local),taps,slot,flush=True)
    received=read_program(layout.n,visible(),local[::-1],taps[::-1])
    assert received==edited
    del edited
    gc.collect()
    rec=SimpleNamespace(edit=OneSix(received))
    m=RankedPair(rec)
    assert m.first is None and m.patterns==({y:1},) and m.rule.constants==1
    (s,)=m.sectors
    assert s.rank==2 and s.target==1 and m.hit(Random(5100))
    first,_=find(m.rule,lambda by,st:Sector(by).try_word(Random(345)))
    w=representative(m.rule,first)
    guard=m.guard
    word=force_rows(guard,[(guard.mark,1),*zip(guard.primary,w,strict=True)])
    assert word.keys()==guard.names
    sel=guard.lift({v for v,b in word.items() if b})
    assert rec.edit.accepts(sel)
    assert verify_program_return(received,sel,True)==(0,1)
    print("numbered positive",m.rule.mass(*first).bit_length(),"pair",(0,1),flush=True)


if __name__=="__main__":
    import sys
    if "--numbered" in sys.argv:
        numbered()
    else:
        exact_law()
        signed()
        growth()
