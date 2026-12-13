"""Exhaust the three extra-bit rules and price the actual measured XOR.

Default: check every 50-name lift on both signs of the balanced rule.
The 74-name and fresh controls check representative physical words alongside
the full counts. Bundle coordinates are predecoded, as in CheckBundles.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from types import SimpleNamespace

import z3

from check_signed_gate_recovery_for_qhorn_prism_markers import branch_measure
from check_the_guarded_split_twice_at_the_numbered_prism_marker import data
from counting_legal_moves_on_two_mixed_prism_constants import ConflictPair, legal
from one_spare_change_on_the_mixed_six_use_prism_guard import OneSpare
from packed_names_for_both_paths_on_the_six_regular_guard import (
    CheckBundles, actual_program, all_pivots_true, first_code, one_variable)
from paying_for_unbalanced_branches_of_a_signed_prism_guard import (
    CombinedExtension, components)
from two_constant_words_at_the_signed_prism_marker import certified_coin
from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard


def all_words(n,clauses):
    bits = [z3.Bool("v%d"%i) for i in range(n)]
    s = z3.Solver()
    s.add([z3.Or([bits[abs(x)-1]==(x>0) for x in c]) for c in clauses])
    words = set()
    while s.check()==z3.sat:
        m = s.model()
        w = tuple(int(bool(m.eval(x,model_completion=True))) for x in bits)
        words.add(w)
        s.add(z3.Or([x!=bool(b) for x,b in zip(bits,w,strict=True)]))
    assert s.check()==z3.unsat
    return words


def test_shape(g):
    n = g.N
    rows = g.clauses
    assert len(rows)==2*n-1 and len(components(rows))==1
    assert len({frozenset(map(abs,c)) for c in rows})==len(rows)
    degrees = Counter(abs(x) for c in rows for x in c)
    assert degrees==g.degrees and set(degrees)==set(range(1,n+1))
    assert legal(n,rows)==(((),(n,)),1,0)
    assert certified_coin(n,1).error<Fraction(1,8)
    for v in range(1,n+1):
        for b in (0,1):
            # Count blockers with multiplicity.
            assert sum(all((b^(abs(x)==v))!=(x>0) for x in c) for c in rows)==int((v,b)!=(n,1))


def actual(g,words,inv,every):
    program = actual_program(g.N,g.clauses,inv)
    rec = data(SimpleNamespace(program=program))
    packing = CheckBundles(program)
    # Pass a strict upper bound on q only for the inherited temperature check.
    # All counts are the original floor counts. The error includes actual heat.
    n = packing.N
    assert Fraction(524643,134217728)<Fraction(1,128)
    assert 13*n+217>g.N+4
    rec.law = SimpleNamespace(N=n,q=Fraction(1,1<<(7*(2*n+31))))
    a = ConflictPair(rec)
    assert a.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in g.clauses)
    assert (a.cubes,a.vertices,a.edges)==(((),(g.N,)),1,0)
    p = a.coin.probability()
    rate = Fraction(len(words),1+len(words))
    assert abs(p-rate)+Fraction(1,1<<(g.N+4))<=a.coin.error<Fraction(1,8)
    rng = Random(72)
    assert all(set(a.draw(rng))<={0,1} for i in range(100))
    try:
        CombinedExtension(a.g)
    except ValueError as err:
        assert "no strict combined drop" in str(err)
    else:
        raise AssertionError("check the combined incumbent")
    pins,limit = branch_measure(rec)
    assert pins>limit
    # Include both constants and every possible z above them.
    tested = sorted(words) if every else sorted(w for w in words if len(set(w[:-1]))==1)
    if not every and len(words)>3:
        for bit in (0,1):
            tested.append(min(w for w in words if len(set(w[:-1]))==2 and w[-1]==bit))
    sols = first_code(rec,a.g,tested)
    assert len(set(sols))==len(sols)
    assert Counter(int(rec.marker in w)^inv for w in sols)=={0:1,1:len(tested)}
    pairs = Counter(packing.verify(w,int(i!=0)) for i,w in enumerate(sols))
    assert pairs=={(0,0):1,(0,1):len(tested)}
    print("measured",g.mode,g.N,inv,"budget",pins,limit,"counts",rate,
          "dyadic",a.coin.ones,a.coin.bits,"tested",pairs,flush=True)


def run():
    all_pivots_true()
    total = 0
    for base,bad in product((49,73),(True,False)):
        old = one_variable(bad) if base==49 else SixGuard.compile(1,((1,),(-1 if bad else 1,)))
        vals = all_words(old.N,old.clauses)
        assert old.N==base and len(vals)==(2 if bad else (98 if base==49 else 1010))
        assert {w[:2] for w in vals if len(set(w))==2}==({(1,0)} if not bad else set())
        assert sum(not any(w[:2]) for w in vals)==1
        for mode in ("fresh","chain","balanced"):
            g = OneSpare(old,mode)
            test_shape(g)
            words = all_words(g.N,g.clauses)
            assert {g.project(w) for w in words}==vals
            assert words=={w for v in vals for w in g.extensions(v)}
            i,j = g.ends
            losses = sum(v[i]>v[j] for v in vals)
            assert losses==(504 if base==73 and not bad else 0)
            assert len(words)==2*len(vals)-1-(losses if mode!="fresh" else 0)
            total += len(words)
            print("source, bad, mode, old, new, degree",base,bad,mode,len(vals),
                  len(words),sorted(Counter(g.degrees.values()).items()),flush=True)
            if mode!="chain":
                for inv in (False,True):
                    actual(g,words,inv,base==49 and mode=="balanced")
    print("total extended words",total)


if __name__=="__main__":
    run()
