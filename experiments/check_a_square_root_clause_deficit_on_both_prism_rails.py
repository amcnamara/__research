"""Count signed changes, test exact-size constructions and compare actual prism pairs."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod
from random import Random
from types import SimpleNamespace

import networkx as nx
import z3

from check_one_spare_change_at_both_physical_prism_taps import all_words
from check_the_guarded_split_twice_at_the_numbered_prism_marker import data
from check_the_one_sixth_guarded_prism_marker import ok
from counting_independent_moves_at_a_guarded_prism_deficit import (
    DeficitPair, bounded_coin, degree_product, guaranteed_words, ordered_sizes)
from counting_legal_moves_on_two_mixed_prism_constants import legal, move_graphs
from packed_names_for_both_paths_on_the_six_regular_guard import (
    CheckBundles, actual_program, all_pivots_true, first_code, one_variable)
from pair_conflicts_on_new_primaries_at_a_guarded_prism_deficit import DeficitGuard


def graphs():
    sizes = joint = ir = seq = exact = 0
    for G in nx.graph_atlas_g():
        g = {x:set(G[x]) for x in G}
        counts = [0]*(len(g)+1)
        for w in product((0,1),repeat=len(g)):
            if not any(w[x] and w[y] for x,y in G.edges()):
                counts[sum(w)] += 1
        k = ordered_sizes(g)
        a,b,c = sum(k),degree_product(g),sum(counts)
        assert all(x<=y for x,y in zip(k,counts,strict=True))
        assert max(a,b)<=c
        sizes += len(counts)
        joint += 1
        ir += a<b
        seq += a>b
        exact += max(a,b)==c
    print("graphs, coefficients, irregular wins, prefix wins, exact",joint,sizes,ir,seq,exact)
    rng = Random(54)
    trials = ext = 0
    for n in range(3,12):
        for rep in range(70):
            f = []
            for _ in range(rng.randrange(1,2*n+1)):
                i,j,k = rng.sample(range(1,n+1),3)
                s = rng.choice((1,-1))
                f.append((-i*s,j*s,k*s))
            a = guaranteed_words(n,f,irregular=False)
            b = guaranteed_words(n,f)
            w = sum(ok(v,f) for v in product((0,1),repeat=n))
            c = bounded_coin(n,b)
            assert a<=b<=w and abs(c.probability()-Fraction(w,w+1))+Fraction(1,1<<(n+4))<=c.error
            ext += b>a
            trials += 1
    print("signed mixtures and product improvements",trials,ext)


def shape(g):
    n = g.N
    H = nx.Graph()
    for c in g.clauses:
        assert len(set(map(abs,c)))==3 and min(c)<0<max(c)
        H.add_edges_from(combinations(map(abs,c),2))
    assert len(H)==n and nx.is_connected(H)
    assert 2*n-len(g.clauses)==g.d
    empty,seen = move_graphs(n,g.clauses)
    m = g.old.N+1
    assert not empty and set(seen)==set(range(m,n+1))
    assert sorted((i-m,j-m) for i in seen for j in seen[i] if i<j)==sorted(g.edges)


def equivalent(g):
    """Attack either direction on arbitrary words, allowing inconsistent private bits."""
    bits = [z3.Bool("x%d"%i) for i in range(g.N)]
    z = bits[g.old.N:]
    def sat(rows):
        return z3.And([z3.Or([bits[abs(x)-1]==(x>0) for x in c]) for c in rows])
    predicted = z3.And(sat(g.old.clauses),
        z3.Implies(z3.Not(bits[0]),z3.And([z3.Not(x) for x in z])),
        z3.Implies(bits[1],z3.And([z3.Or(z[i],z[j]) for i,j in g.edges])))
    s = z3.Solver()
    s.add(sat(g.clauses)!=predicted)
    assert s.check()==z3.unsat


def measured(g,W,words):
    for inv in (False,True):
        program = actual_program(g.N,g.clauses,inv)
        rec = data(SimpleNamespace(program=program))
        packing = CheckBundles(program)
        n = packing.N
        assert Fraction(524643,134217728)<Fraction(1,128)
        assert 13*n+217>g.N+4
        rec.law = SimpleNamespace(N=n,q=Fraction(1,1<<(7*(2*n+31))))
        reader = DeficitPair(rec)
        assert reader.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in g.clauses)
        assert reader.bound==g.no_count==65
        assert guaranteed_words(g.N,reader.g.clauses,irregular=False)==65
        assert max(map(len,reader.cubes))==3
        err = Fraction(1,1<<(g.N+4))
        rho = Fraction(W,W+1)
        assert abs(reader.prior.probability()-rho)-err>Fraction(1,30)
        assert abs(reader.coin.probability()-rho)+err<=reader.coin.error<Fraction(1,132)
        sels = first_code(rec,reader.g,words)
        assert len(set(sels))==len(sels)
        assert Counter(int(rec.marker in w)^inv for w in sels)=={0:1,1:len(words)}
        taps = Counter(packing.verify(w,int(i!=0)) for i,w in enumerate(sels))
        assert taps=={(0,0):1,(0,1):len(words)}
        print("sign, labels, exact counts, taps, prior/new dyadic numerators, bits",
              inv,program.m,W,taps,reader.prior.ones,reader.coin.ones,reader.coin.bits,flush=True)


def controls():
    all_pivots_true()
    arrows = total = 0
    for bad in (True,False):
        base = one_variable(bad)
        orig = sorted(all_words(base.N,base.clauses))
        assert len(orig)==(2 if bad else 98)
        for sizes in ((2,),(3,),(4,),(2,2),(3,3,3)):
            g = DeficitGuard.cliques(base,sizes)
            shape(g)
            equivalent(g)
            w = g.no_count+(len(orig)-2)*(1<<g.d)
            assert guaranteed_words(g.N,g.clauses)==g.no_count
            assert guaranteed_words(g.N,g.clauses,irregular=False)==g.no_count
            count = 0
            precise = []
            for v in orig:
                for s in product((0,1),repeat=g.d):
                    test = g.compatible(v,s)
                    assert test==ok(v+s,g.clauses)
                    count += test
                    total += 1
                    if test and (v[0]==v[1] or s in ((0,)*g.d,(1,)*g.d)):
                        precise.append(v+s)
            assert count==w
            print("source conflict, sizes, count, projected tests",bad,sizes,count,len(precise),flush=True)
            if g.d==9:
                assert w==(65 if bad else 49217)
                measured(g,w,precise)
        # A repeated pair is illegal. An arbitrary graph need not be a union of cliques.
        for G in nx.graph_atlas_g():
            if len(G)>5 or G.size()>len(base.rails[1]):
                continue
            g = DeficitGuard(base,len(G),G.edges())
            shape(g)
            equivalent(g)
            arrows += 1
    print("signed attachment equivalences beyond clique controls, literal trials",arrows,total)


def sizes():
    attempts = 0
    for n in range(2048,2096):
        for d in (0,1,isqrt(n),3*isqrt(n),n//2):
            g = DeficitGuard.prescribed(1,((1,),(-1,)),n,d)
            assert guaranteed_words(n,g.clauses)==g.no_count
            assert len(g.edges)<=len(g.old.rails[1])
            assert 15+5*(2+g.added_literals)+48*(1+g.extra)==n-d
            assert (g.N,2*g.N-len(g.clauses))==(n,d)
            attempts += 1
    print("prescribed dimensions",attempts)
    for n in (2048,8192,16384):
        for d in (isqrt(n), 2*isqrt(n), isqrt(n)*isqrt(isqrt(n))):
            yes = DeficitGuard.prescribed(1,((1,),(1,)),n,d)
            no = DeficitGuard.prescribed(1,((1,),(-1,)),n,d)
            assert yes.sizes==no.sizes and yes.extra==no.extra
            assert yes.no_count==guaranteed_words(n,yes.clauses)==guaranteed_words(n,no.clauses)
            assert len(yes.edges)==len(no.edges)
            v = yes.old.encode((1,)+(0,)*yes.extra)
            assert ok(v+(0,)*d,yes.clauses) and ok(v+(1,)*d,yes.clauses)
            print("n,d,cliques,edges,extra,NO bits",n,d,len(yes.sizes),
                  len(yes.edges),yes.extra,no.no_count.bit_length(),flush=True)


if __name__=="__main__":
    graphs()
    sizes()
    controls()
