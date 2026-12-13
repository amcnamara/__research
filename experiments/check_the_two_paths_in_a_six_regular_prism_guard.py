"""Test six-regular amplification from original signed clauses.

The SAT comparisons quantify over every emitted bit, including private sites.
For a check all the way to the measured names use the separate packed reader.
"""

from collections import Counter
from itertools import product
from random import Random

import networkx as nx
import z3

from branching_on_components_of_a_received_signed_prism_guard import BranchExtension
from check_component_branches_of_the_signed_prism_guard import forward
from check_signed_gate_recovery_for_qhorn_prism_markers import branch_measure
from check_the_one_sixth_guarded_prism_marker import check, ok, selection
from packed_names_for_both_paths_on_the_six_regular_guard import one_variable
from reaching_a_late_exhaustive_search_on_the_guarded_prism import LatePair
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard, chart
from two_constant_words_at_the_signed_prism_marker import flips
from two_directed_choices_at_a_six_regular_mixed_prism_guard import (
    LOCK, SixGuard, literal_rows, satisfied)


def lock():
    table = Counter()
    private = []
    for w in product((0,1), repeat=7):
        assert satisfied(w,LOCK) == ok(w,literal_rows(LOCK))
        if satisfied(w,LOCK):
            table[w[:2]+w[5:]] += 1
            if w[:2] == (1,0):
                private.append(w[2:5])
    assert table == {(0,0,0,0):1,(0,0,0,1):1,(1,1,0,1):1,(1,1,1,1):1,
                     (0,0,1,0):4,(1,0,1,0):4,(1,1,1,0):4}
    assert private == [(0,0,1),(0,1,0),(0,1,1),(1,0,1)]
    # First activation test, before balancing endpoints and private degrees.
    A,B,C,D,P,Q,U = 0,1,5,6,7,8,9
    for bad in (False,True):
        heads = LOCK + ((C,1,D,P),(D,0,C,U),(P,1,Q,B),(Q,1,A,D),
                        (U,0,P,Q if bad else B),(P,0,A,Q),(Q,0,B,A),
                        (U,1,A,B),(D,1,A,B),(C,0,A,B))
        rows = literal_rows(heads)
        assert len({frozenset(map(abs,c)) for c in rows}) == 20
        assert max(Counter(abs(x) for c in rows for x in c).values()) == 9
        keep = [v for v in product((0,1), repeat=10) if ok(v,rows)]
        assert len(keep) == (2 if bad else 6)
    print("lock", table, "unbalanced test", (6,2))
    return private


def structure(g):
    n = g.N
    check(n,g.clauses,6)
    # Recover head and bit from literal signs without using g.heads.
    heads = {}
    by_head = {}
    for row in g.clauses:
        bit = int(sum(x>0 for x in row)==2)
        u, = (abs(x)-1 for x in row if (x<0)==bit)
        targets = tuple(abs(x)-1 for x in row if (x<0)!=bit)
        assert len(targets) == 2 and (u,bit) not in heads
        heads[u,bit] = targets
        by_head[u,bit] = row
    assert len(heads)==2*n and max(map(len,flips(n,g.clauses)))==0
    for b in (0,1):
        graph = nx.DiGraph()
        graph.add_nodes_from([0,1,*range(5,n)])
        for i in range(5,n):
            for j in heads[i,b]:
                assert j in graph
                graph.add_edge(i,j)
        assert nx.is_directed_acyclic_graph(graph)
        assert {x for x,d in graph.out_degree() if d==0} == {0,1}
    for u in range(n):
        for b in (0,1):
            v = [b]*n
            v[u] ^= 1
            assert not ok(v,[by_head[u,1-b]])


def universal(g):
    p = [z3.Bool("x%d"%i) for i in range(g.N)]
    solver = z3.Solver()
    for c in g.clauses:
        solver.add(z3.Or([p[abs(x)-1]==(x>0) for x in c]))
    solver.add(z3.Or(p),z3.Or([z3.Not(x) for x in p]))
    error = [z3.Not(p[0]),p[1]]
    for r,s in zip(*g.rails,strict=True):
        error.extend([z3.Not(p[r]),p[s]])
    if hasattr(g,"routes"):
        arms = [(p[g.positions[i]],p[g.positions[j]]) for i,j in g.routes.branches]
        error.extend(z3.And(a,b) for a,b in arms)
        error.extend(z3.And([arms[abs(x)-1][0]==(x<0) for x in c]) for c in g.routes.f)
    assert solver.check(z3.Or(error))==z3.unsat
    st = solver.check()
    assert st in (z3.sat,z3.unsat)
    if st==z3.sat and hasattr(g,"routes"):
        m = solver.model()
        g.decode([int(bool(m.eval(t,model_completion=True))) for t in p])
    return st==z3.sat


def lifts(g,private):
    r = g.routes
    yield (0,)*g.N
    yield (1,)*g.N
    for v in product((0,1),repeat=r.n+r.extra):
        if ok(v,r.f):
            base = g.encode(v)
            for t in private:
                w = base[:2]+t+base[5:]
                assert ok(w,g.clauses) and g.decode(w)==v
                yield w


def trial(g,private):
    structure(g)
    values = list(lifts(g,private))
    assert len(set(values))==len(values)
    assert universal(g)==(len(values)>2)
    return values


def controls(private):
    rng = Random(6)
    runs = []
    for n in range(1,6):
        for j in range(12):
            f = tuple(tuple(rng.choice((-1,1))*rng.randrange(1,n+1)
                            for _ in range(rng.randint(1,3))) for _ in range(n*2))
            runs.append(SixGuard.compile(n,f,j%3))
    for m in range(1,9):
        f = tuple(product([1,-1],[2,-2],[3,-3]))[:m]
        runs.append(SixGuard.compile(3,f,2))
    counts = [len(trial(g,private)) for g in runs]
    assert counts[-8:]==[2+16*j for j in range(7,-1,-1)]
    print("instances, unsatisfiable, min/max size, signed rows, distinct lifts per input summed",
          len(runs),counts.count(2),min(g.N for g in runs),max(g.N for g in runs),
          sum(len(g.clauses) for g in runs),sum(counts))


def old_tests(rec,h):
    cost,limit = branch_measure(rec)
    assert cost>limit
    for fail,msg in ((lambda: chart(h.n,h.clauses),"outside q-Horn"),
                     (lambda: BranchExtension(h),"no balanced variable"),
                     (lambda: LatePair(rec),"no certified split")):
        try:
            fail()
        except ValueError as e:
            assert msg in str(e)
        else:
            raise AssertionError("prior reader accepted")
    return cost,limit


def services(private):
    for bad in (False,True):
        f = ((1,),(-1 if bad else 1,))
        small = one_variable(bad)
        structure(small)
        assert small.N==49 and universal(small)==(not bad)
        for h in (0,2,5):
            g = SixGuard.compile(1,f,h)
            assert g.N==73+48*h
            words = trial(g,private)
            assert len(words)==(2 if bad else 2+4*(1<<h))
            print("bad, extra, emitted size, guaranteed words",bad,h,g.N,len(words),flush=True)
        for inv in (False,True):
            for g in (small,SixGuard.compile(1,f)):
                rec = forward(g.N,g.clauses,inv)
                h = SignedGuard(rec,allow_rail_first=True)
                assert h.clauses==tuple(tuple(sorted(c,key=abs)) for c in g.clauses)
                budget = old_tests(rec,h)
                if g is small:
                    vals = [(0,)*g.N,(1,)*g.N]
                else:
                    vals = list(lifts(g,private))
                full = {selection(rec,h,v) for v in [None]+vals}
                assert len(full)==1+len(vals)
                print("service, bad, inverted, sites, final labels, old budget, tested covers",
                      bad,inv,g.N,len(rec.triples),budget,len(full),flush=True)


if __name__=="__main__":
    choices = lock()
    controls(choices)
    services(choices)
