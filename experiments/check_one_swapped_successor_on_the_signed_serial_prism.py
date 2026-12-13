"""One same-class transposition, constant survivors, old signs and true weights."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from sys import argv
from types import SimpleNamespace

import numpy as np

from check_numbered_branch_taps_on_the_switched_prism import (
    ActiveFiber, BlueSearch, PaidPair, SignedPaths, actual_program,
    branch_slot, data, labelled, switched)
from check_receiving_colored_prism_joins_from_numbered_measurements import (
    ReceivedJoin, Split, original_bits, scramble)
from one_coalesced_cycle_at_the_original_serial_prism_tap import (
    OneSix, ReadOneSix, midpoint, transpose)
from packed_names_for_both_paths_on_the_six_regular_guard import service_word


def tiny(inv):
    prog = Split(((1,2,3),(4,5,6))*3,inv,by_color=True).program
    r = int(not inv)
    changed = transpose(prog,r,r+3)
    indexed = []
    for j,program in enumerate((prog,changed)):
        reader,obs,tap = scramble(program,2)
        indexed.append((dict(obs),tap))
        if j:
            try:
                ReceivedJoin(reader,(),obs,tap)
            except ValueError as e:
                assert "calibrated program" in str(e)
            else:
                raise AssertionError("three-cycle reader should decline")
        model = (ReadOneSix if j else ReceivedJoin)(reader,(),obs,tap)
        assert model.program==program
        if j:
            assert model.edit.original==prog and model.edit.pair==(r,r+3)
        hits = Counter()
        rng = Random(521)
        for x,y in product(range(3),repeat=2):
            sel = (x,3+y)
            if j and (x==r)!=(y==r):
                continue
            named = original_bits(reader,model.lift(sel,rng))
            assert all(named[s]^named[t]==a for (s,t),a in obs)
            assert named[tap[0]]^named[tap[1]]==((x==r)^inv)
            hits[int(x==r)] += 1
        pair = hits[0],hits[1]
        assert pair==((4,1) if j else (6,3))
        lo,hi = model.interval(pair)
        assert lo<=Fraction(pair[1-inv],sum(pair))<=hi
        assert hi-lo<Fraction(1,1<<200)
        print("inversion, edit, spin count, measured pairs, membership",inv,j,
              model.law.N,len(obs),pair,flush=True)
    old,new = [d for d,t in indexed]
    assert indexed[0][1]==indexed[1][1]
    assert len(old.keys()-new.keys())==len(new.keys()-old.keys())==60
    assert all(new[k]==old[k] for k in old.keys() & new.keys())


def check_serial(positive):
    g = switched(1,[(1,),(1 if positive else -1,)])
    z,y = [g.positions[j]+1 for j in g.routes.branches[1]]
    p = SignedPaths(g.clauses)
    weighted = [(None,1),((0,)*g.N,1),((1,)*g.N,1)]
    sub = Counter()
    for core in BlueSearch(p).groups():
        f = ActiveFiber(p,core)
        w = f.unrank(f.mass-1)
        weighted.append((tuple(w[i] for i in range(1,g.N+1)),f.mass))
        sub[core[z],core[y]] += f.mass
    assert sub==({(1,0):746496,(0,1):717120,(0,0):147456} if positive else {(1,0):155520})
    print("positive, grouped nonconstant masses at (z,y)",positive,dict(sub),flush=True)
    for inv in (False,True):
        prog = actual_program(g.N,g.clauses,inv)
        rec = data(SimpleNamespace(program=prog))
        paid = PaidPair(rec)
        guard = paid.g
        assert paid.rule.first[z]==1
        primary = guard.primary[z-1]
        bar = guard.rows[0][0]
        slack, = {q for row in guard.rows if primary in row and bar in row
                  for q in row if q not in (primary,bar)}
        e = next(guard.edges[3*i,3*i+row.index(slack)]
                 for i,row in enumerate(guard.rows) if slack in row)
        cases = [(e,branch_slot(guard,1)),
                 (rec.marker,branch_slot(guard,y,inv)),
                 (branch_slot(guard,2),branch_slot(guard,z))]
        original = np.array(prog.parts(),dtype=np.int32)
        lifts = []
        for w,count in weighted:
            sel = labelled(rec,guard,w)
            service = service_word(prog,sel)
            assert (service[prog.marker-1]^inv)==int(w is not None)
            assert np.all(service[original-1].sum(axis=2)==1)
            lifts.append((sel,service,count))
        for c,(s,t) in enumerate(cases):
            edited = transpose(prog,s,t)
            decoded = OneSix(edited)
            assert not edited.advances(3) and decoded.original==prog
            assert decoded.record.triples==rec.triples and decoded.record.marker==rec.marker
            assert edited.marker==prog.marker and edited.default==prog.default
            new = np.array(edited.parts(),dtype=np.int32)
            diff = np.argwhere(original!=new)
            assert diff.shape==(2,3) and np.all(diff[:,0]==2) and np.all(diff[:,2]==0)
            assert {u for _,u,_ in diff}=={prog.successor.index(s),prog.successor.index(t)}
            total = [0,0]
            kept = 0
            for j,(sel,service,mass) in enumerate(lifts):
                ok = decoded.accepts(sel)
                assert ok==bool(np.all(service[new-1].sum(axis=2)==1))
                if ok:
                    kept += 1<=j<=2
                    assert np.array_equal(service_word(edited,sel),service)
                    total[int(j>0)] += mass
            assert kept==c and total==[1,c+(864576,717120,864576)[c]*positive]
            print("inverted, old constants retained, slots, actual XOR counts",inv,c,(s,t),total,flush=True)


def accuracy():
    for n,c in product(range(2,150),range(3)):
        delta = Fraction(1,1<<(13*n+217))
        for w in (c,1<<n):
            assert abs(midpoint(c,n)-Fraction(w,w+1))+delta<Fraction(1,2*(1+c))


if __name__=="__main__":
    accuracy()
    for b in (False,True):
        tiny(b)
    if "--tiny" not in argv:
        for b in (False,True):
            check_serial(b)
