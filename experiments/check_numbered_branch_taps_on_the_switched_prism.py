"""Exact branch counts and measured lifts. Run with --prints for the large prisms."""

from collections import defaultdict
from itertools import product
from sys import argv
from types import SimpleNamespace

import numpy as np

from check_exact_prism_sampling_across_late_sat_branches import (
    ActiveFiber, BlueSearch, CheckBundles, PaidPair, SignedPaths,
    actual_program, all_pivots_true, data, ok, real_pair, switched)
from check_registered_positive_heat_after_blue_fork_search import gap_one
from reading_one_blue_branch_in_a_serial_prism import amplified, branch_slot, place_first, shifted_reserve


def controls():
    yield switched(1,[(1,),(-1,)]),(2,155521)
    yield switched(1,[(1,),(1,)]),(864578,746497)
    for (g,w),z0 in zip(real_pair(),(2,219620865026),strict=True):
        yield g,(z0,w+1-z0)


def census(g,expected):
    z = g.positions[g.routes.branches[1][0]]+1
    p = SignedPaths(g.clauses)
    counts = [2,1]  # independent default, all zero, all one
    samples = {}
    groups = [0,0]
    for w in BlueSearch(p).groups():
        f = ActiveFiber(p,w)
        assert f.mass>0
        bit = w[z]
        counts[bit] += f.mass
        groups[bit] += 1
        if bit not in samples:
            u = f.unrank(f.mass-1)
            samples[bit] = tuple(u[x] for x in range(1,g.N+1))
    print("primary count, probe, distinct cores, branch counts, default counts",
          g.N,z,groups,counts,[1,sum(counts)-1],flush=True)
    assert tuple(counts)==expected
    words = [(0,)*g.N,(1,)*g.N,*samples.values()]
    assert all(ok(w,g.clauses) for w in words)
    return z,words


def labelled(rec,g,w):
    """Same gate propagation as g.complete, via incident row worklists."""
    if w is None:
        return g.lift(g.default)
    pin,rows = g.propagate(1)
    at = defaultdict(list)
    for row in rows:
        assert len(set(row))==len(row)
        for x in row:
            at[x].append(row)
    work = list(zip(g.primary,w,strict=True))
    while work:
        x,b = work.pop()
        if x in pin:
            assert pin[x]==b
            continue
        pin[x] = b
        for row in at[x]:
            rem = 1-sum(pin.get(y,0) for y in row)
            free = [y for y in row if y not in pin]
            assert 0<=rem<=len(free)
            if rem==0 or len(free)==1:
                work.extend((y,rem) for y in free)
    assert pin.keys()==g.names
    sel = g.lift({x for x,b in pin.items() if b})
    assert len(sel)*3==len(rec.triples)
    assert all(len({rec.triples[i][j] for i in sel})==len(sel) for j in range(3))
    return sel


def free_probe(a,e):
    """The unused endpoint after three incidences on source 3*e+1."""
    idx = 4+6*e
    seat = len(a.old)+12*idx+(0 if a.first[idx] else 5)+2
    assert not np.any(a.links[:,:2]==seat)
    return seat


def branches(g,z,words,inverse,physical,expected_first=1):
    program = actual_program(g.N,g.clauses,inverse)
    rec = data(SimpleNamespace(program=program))
    paid = PaidPair(rec)
    guard = paid.g
    assert guard.clauses==tuple(tuple(sorted(c,key=abs)) for c in g.clauses)
    assert paid.rule.first[z]==expected_first
    positive,opposite = [branch_slot(guard,z,inv) for inv in (False,True)]
    slot = opposite if inverse else positive
    new,perm = place_first(program,slot)
    restored = data(SimpleNamespace(program=new))
    print("blocks, inversion, ordinary and opposite slots",program.m,inverse,positive,opposite,flush=True)
    records = []
    for word in [None]+words:
        a = int(word is not None)
        b = word[z-1] if a else 0
        sel = labelled(rec,guard,word)
        other = tuple(sorted(perm[e] for e in sel))
        assert ((rec.marker in sel)^inverse)==a
        assert (positive in sel)==b and (opposite in sel)!=b
        assert ((restored.marker in other)^inverse)==b
        assert all(len({restored.triples[e][j] for e in other})==len(sel) for j in range(3))
        records.append((a,b,sel,other))
    if not physical:
        return

    old = CheckBundles(program)
    assert old.probe==(free_probe(old,rec.marker),int(inverse))
    tap = free_probe(old,positive)
    mate = free_probe(old,opposite)
    assert len({tap,mate,old.probe[0]})==3
    print("N, ordinary last two, opposite last two",old.N,
          [(old.N+30*j+29,old.N+30*j+30) for j in (tap,mate)],flush=True)
    for a,b,sel,_ in records:
        assert old.verify(sel,a)==(0,a)
        # Actual gap-one exterior. Restore its unique deleted old bit.
        u = gap_one(old,sel,a)
        bits = np.unpackbits(np.frombuffer(u.to_bytes((old.N+7)//8,"little"),
                                           dtype=np.uint8),bitorder="little")[:old.N]
        bits[np.argmax(old.old)] = 1
        for i,phase,answer in ((tap,0,b),(mate,1,b),(tap,1,1-b)):
            assert (bits[i]^phase)==answer
            names = bits.astype(np.uint32)
            names[i] = phase | (answer<<29)
            x,y,t = old.links.T
            assert np.array_equal(names[x]^names[y],t)
            assert np.array_equal(np.bitwise_count(names)&1,bits)
            v = int(names[i])
            assert all((((v>>j)^(v>>(j+1)))&1)==(phase if j==0 else 0)
                       for j in range(0,28,2))
            assert (((v>>28)^(v>>29))&1)==answer
            # If the fourteen checks are left on the OLD tap instead,
            # flipping lane 0 and lane 29 on i preserves every observation.
            assert (int(bits[i])^1^(1<<29)).bit_count()%2==int(bits[i])
    first = CheckBundles(new)
    assert first.N==old.N and first.probe==old.probe
    delta = old.links!=first.links
    assert delta[:,0].sum()==12 and not delta[:,1:].any()
    for a,b,_,other in records:
        assert first.verify(other,b)==(0,b)
    print("verified old, branch, complement, first-row records",len(records),
          "changed named comparisons",30*int(delta.sum()),flush=True)


def reserve_test():
    # Literal parser-independent comparison on a small complete prism.
    from linear_positive_triples_on_a_programmable_prism import Split
    row = ((1,2,3),)*3
    p = Split(row,by_color=True).program
    job = p.prism()
    for s,inv in product(range(p.m),range(2)):
        second = shifted_reserve(job,s,inv)
        assert second.probe[1]==inv
        assert second.checks==job.checks
        assert not any(second.probe[0] in (a,b) for a,b,_ in job.checks)


if __name__=="__main__":
    reserve_test()
    all_pivots_true()
    # The all-one trial always works. The earlier all-zero trial
    # can itself find a hidden assignment on some YES inputs.
    for first in (0,1):
        g,z = amplified(1,((1,1,2*first-1),),1)
        words = [tuple(g.encode([1,b,1,1])) for b in (1,0)]
        branches(g,z,words,False,False,expected_first=first)
        print("amplified signed trial at switch",first,flush=True)
    if "--trials-only" in argv:
        raise SystemExit(0)
    for g,counts in controls():
        z,words = census(g,counts)
        if g.N==141:
            for inv in (False,True):
                branches(g,z,words,inv,"--prints" in argv)
