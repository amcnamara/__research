"""Replay two and three spare changes and attain the paired sixth-power bound."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random
from types import SimpleNamespace

import networkx as nx
import z3

from check_one_spare_change_at_both_physical_prism_taps import all_words
from check_the_guarded_split_twice_at_the_numbered_prism_marker import data
from check_the_one_sixth_guarded_prism_marker import ok
from check_the_two_directed_cycles_of_a_mixed_prism_guard import narrow
from cliques_on_both_signed_prism_rails_at_six_uses import (
    BothRails, SixUsePair, degree_six_bound)
from counting_independent_moves_at_a_guarded_prism_deficit import guaranteed_words
from counting_legal_moves_on_two_mixed_prism_constants import move_graphs
from one_spare_change_on_the_mixed_six_use_prism_guard import OneSpare
from packed_names_for_both_paths_on_the_six_regular_guard import (
    CheckBundles, actual_program, all_pivots_true, first_code, one_variable)
from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard, literal_rows


def shape(n, d, clauses):
    scopes = {frozenset(map(abs,c)) for c in clauses}
    assert len(scopes) == len(clauses) == 2*n-d
    assert all(len(s) == 3 for s in scopes)
    assert all(min(c)<0<max(c) for c in clauses)
    use = Counter(abs(x) for c in clauses for x in c)
    assert Counter(use.values()) == Counter({5:3*d, 6:n-3*d})
    union = nx.utils.UnionFind(range(1,n+1))
    for s in scopes:
        union.union(*s)
    assert len(list(union.to_sets())) == 1
    return move_graphs(n,clauses)


def two_and_three():
    for bad in (True,False):
        old = one_variable(bad)
        start = OneSpare(old)
        q = old.pools[1]
        heads = {(u,b):(x,y) for u,b,x,y in start.heads}
        choices = (((0,1), ((1,0),(4,1),(6,2),(8,3))),
                   ((2,3), ((2,5),(5,7),(7,8),(3,6))))
        for d,(to,take) in enumerate(choices,2):
            z = old.N+d-1
            heads[z,1] = tuple(q[i] for i in to)
            for j,k in take:
                i = old.rails[1][j]
                x,y = heads[i,1]
                assert q[k] in (x,y)
                heads[i,1] = (z,y) if x == q[k] else (x,z)
            c = literal_rows(tuple((u,b,x,y) for (u,b),(x,y) in heads.items()))
            a,b = shape(z+1,d,c)
            assert not a and len(b) == d
            assert sum(map(len,b.values())) == 2*(d-2)
            w = all_words(z+1,c)
            actual = Counter(v[:2] for v in w)
            expected = Counter({(0,0):1, (1,1):4 if d==2 else 6})
            if not bad:
                expected[1,0] = 96*(1<<d)
            assert actual == expected
            print("first extension",bad,d,z+1,len(c),len(w),actual)


def printed():
    all_pivots_true()
    for bad in (True,False):
        base = SixGuard.compile(1, ((1,), (-1,) if bad else (1,)),1)
        g = BothRails.cliques(base,((6,),(6,)))
        assert g.N == 133 and g.d == 12 and g.no_count == 14
        a,b = shape(g.N,g.d,g.clauses)
        assert [sorted(map(len,x.values())) for x in (a,b)] == [[5]*6]*2
        assert degree_six_bound(g.N,g.clauses) == 14
        assert guaranteed_words(g.N,g.clauses,irregular=False) == 14
        words = []
        for t in (0,1):
            for j in (None,)+g.parts[t]:
                bits = tuple(int(t^(i==j)) for i in range(base.N,g.N))
                words.append(g.extend((t,)*base.N,bits))
        if bad:
            assert set(words) == all_words(g.N,g.clauses)
        else:
            for b in (0,1):
                v = base.encode((1,b))
                for t in (0,1):
                    words.append(g.extend(v,(t,)*g.d))
        assert all(ok(w,g.clauses) for w in words)
        for inv in (False,True):
            measured(g,bad,words,inv)


def measured(g,bad,words,inv):
    program = actual_program(g.N,g.clauses,inv)
    rec = data(SimpleNamespace(program=program))
    packing = CheckBundles(program)
    n = packing.N
    assert Fraction(524643,134217728) < Fraction(1,128)
    assert 13*n+217 > g.N+4
    rec.law = SimpleNamespace(N=n,q=Fraction(1,1<<(7*(2*n+31))))
    reader = SixUsePair(rec)
    assert reader.g.clauses == tuple(tuple(sorted(c,key=abs)) for c in g.clauses)
    assert reader.bound == reader.earlier == g.no_count == 14
    assert max(map(len,reader.cubes)) == 1 and reader.vertices == 12
    lower = 14 if bad else 14+4*(1<<(1+g.d))
    heat = Fraction(1,1<<(g.N+4))
    W = 14 if bad else 677117966
    assert lower <= W
    expected = Fraction(W,W+1)
    p = reader.coin.probability()
    assert abs(expected-p)+heat <= reader.coin.error < Fraction(1,30)
    prior = reader.prior.probability()
    if bad:
        assert prior < expected and expected-prior-heat > Fraction(1,20)
    else:
        assert prior < expected and expected-prior-heat > Fraction(1,9)
    rng = Random(172)
    assert all(set(reader.draw(rng)) <= {0,1} for _ in range(128))
    sels = first_code(rec,reader.g,words)
    assert len(sels) == len(set(sels))
    assert Counter(int(rec.marker in w)^inv for w in sels) == {0:1,1:len(words)}
    taps = Counter(packing.verify(w,int(i!=0)) for i,w in enumerate(sels))
    assert taps == {(0,0):1,(0,1):len(words)}
    print("bad, inverted, W floor, taps, old and new numerator, bits",bad,inv,
          lower,taps,reader.prior.ones,reader.coin.ones,reader.coin.bits,flush=True)


def literal_count(n, clauses):
    """Finite DPLL control. Sum over every bit, including lost supports."""
    @lru_cache(20000)
    def count(rows, left):
        if not rows:
            return 1<<left
        units = {abs(c[0]):int(c[0]>0) for c in rows if len(c)==1}
        if units:
            cases = [units]
        else:
            supports = nx.utils.UnionFind()
            at = Counter(abs(x) for row in rows for x in row)
            for row in rows:
                supports.union(*map(abs,row))
            groups = list(supports.to_sets())
            if len(groups)>1:
                total = 1<<(left-len(at))
                for names in groups:
                    total *= count(tuple(c for c in rows if abs(c[0]) in names),len(names))
                return total
            v = min(at) if min(at)<=7 else max(at,key=at.get)
            cases = [{v:0},{v:1}]
        total = 0
        for fix in cases:
            out = narrow(rows,fix)
            if out is not None:
                total += count(tuple(out),left-len(fix))
        return total
    ans = count(tuple(clauses),n)
    print("exact",n,ans,count.cache_info(),flush=True)
    count.cache_clear()
    return ans


def equivalence(g):
    """Compare on every Boolean word. Also test unconditional active freedom."""
    bits = [z3.Bool("x%d"%i) for i in range(g.N)]

    def sat(rows):
        return z3.And([z3.Or([bits[abs(x)-1] == (x>0) for x in c]) for c in rows])
    old, updated = sat(g.old.clauses), sat(g.clauses)
    conditions = [old]
    for t, part in enumerate(g.parts):
        for z in part:
            x,y = g.targets[z]
            conditions.append(z3.Implies(bits[z]==bool(t),z3.Or(bits[x]==bool(t),bits[y]==bool(t))))
        for x,y in g.edges[t]:
            conditions.append(z3.Implies(z3.And(bits[0]==bool(t),bits[1]==bool(t)),
                                         z3.Or(bits[x]==bool(t),bits[y]==bool(t))))
    solver = z3.Solver()
    solver.add(updated != z3.And(*conditions))
    assert solver.check() == z3.unsat
    solver = z3.Solver()
    solver.add(old,bits[0],z3.Not(bits[1]),z3.Not(updated))
    result = solver.check()
    if result == z3.sat:
        assert not g.consecutive
        model = solver.model()
        v = tuple(int(bool(model.eval(q,model_completion=True))) for q in bits)
        assert ok(v[:g.old.N],g.old.clauses) and not ok(v,g.clauses)
        try:
            g.extend(v[:g.old.N],v[g.old.N:])
        except ValueError:
            return False
        raise AssertionError("missed invalid extension")
    assert result == z3.unsat
    return True


def totals():
    for bad in (True,False):
        base = SixGuard.compile(1, ((1,), (-1,) if bad else (1,)),1)
        old = literal_count(base.N,base.clauses)
        assert old == (2 if bad else 165314)
        for size in (5,6):
            g = BothRails.cliques(base,((size,),(size,)))
            W = literal_count(g.N,g.clauses)
            assert equivalence(g) == (bad or size==6)
            top = g.no_count + ((old-2)<<g.d)
            if size==6:
                assert W == top == (14 if bad else 677117966)
            elif bad:
                assert W == top == 12
            else:
                assert W == 165740556 == top-3538944
                print("short arm loses",top-W,"extensions")
    fitted = rejected = 0
    old = SixGuard.compile(1, ((1,), (1,)),3)
    for graph in nx.graph_atlas_g():
        if len(graph)>6:
            continue
        n = len(graph)
        complement = nx.complement(graph)
        g = BothRails(old,((n,graph.edges()),(n,complement.edges())))
        sides = shape(g.N,2*n,g.clauses)
        for i,H in enumerate((graph,complement)):
            assert set(sides[i]) == {x+1 for x in g.parts[i]}
            for x in H:
                assert sides[i][g.parts[i][x]+1] == {g.parts[i][y]+1 for y in H[x]}
        if equivalence(g):
            fitted += 1
        else:
            rejected += 1
    print("arbitrary graph and complement, all active extensions versus strict",fitted,rejected)


def prescribed():
    requests = 0
    for n in range(2048,2096):
        for d in (0,1,n%13,12,12*(n.bit_length()-1)):
            g = BothRails.prescribed(1,((1,),(-1,)),n,d)
            assert n == g.N and g.d == d
            shape(n,d,g.clauses)
            coarse = degree_six_bound(n,g.clauses)
            earlier = guaranteed_words(n,g.clauses,irregular=False)
            assert max(coarse,earlier) <= g.no_count
            if d<=12:
                assert earlier == g.no_count == d+2
            if d%12==0:
                assert earlier == coarse == g.no_count == 2*7**(d//12)
            requests += 1
    print("prescribed sizes",requests)
    for n in (4096,8192,16384):
        k = n.bit_length()-1
        for d in (k,12*k,k*k):
            yes = BothRails.prescribed(1,((1,),(1,)),n,d)
            no = BothRails.prescribed(1,((1,),(-1,)),n,d)
            assert yes.consecutive and no.consecutive
            assert yes.extra == no.extra and yes.no_count == no.no_count
            for g in (yes,no):
                assert shape(n,d,g.clauses) == move_graphs(n,no.clauses)
            v = yes.old.encode((1,)+(0,)*yes.extra)
            for t in (0,1):
                assert ok(yes.extend(v,(t,)*d),yes.clauses)
            print("n, d, extra, NO, certificate",n,d,no.extra,no.no_count,
                  degree_six_bound(n,no.clauses))


def paired():
    rng = Random(666)
    total = degree6 = overlap = wins = 0
    for n in range(3,12):
        for _ in range(90):
            rows = set()
            used = Counter()
            for _ in range(rng.randrange(1,4*n+1)):
                a,b,c = rng.sample(range(1,n+1),3)
                if max(used[i] for i in (a,b,c)) == 6:
                    continue
                s = rng.choice((1,-1))
                rows.add((-s*a,s*b,s*c))
                used.update((a,b,c))
            x = degree_six_bound(n,rows)
            y = guaranteed_words(n,rows)
            g0,g1 = move_graphs(n,rows)
            degree6 += any(len(v)==6 for g in (g0,g1) for v in g.values())
            overlap += len(set(g0)|set(g1)) == n
            wins += x>y
            total += 1
            assert max(x,y)<=sum(ok(v,rows) for v in product((0,1),repeat=n))
    rows = [(-2,1,j) for j in range(3,9)]
    a,b = move_graphs(8,rows)
    assert len(b[1]) == 6 and not a[1]
    assert degree_six_bound(8,rows) <= sum(ok(v,rows) for v in product((0,1),repeat=8))
    print("random, max contacts six, possible overlap, improvements",total,degree6,overlap,wins)


if __name__ == "__main__":
    two_and_three()
    paired()
    totals()
    prescribed()
    printed()
