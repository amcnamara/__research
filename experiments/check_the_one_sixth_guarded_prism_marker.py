"""Compare actual marked sectors with and without nonconstant assignments."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from sys import argv

from branching_on_components_of_a_received_signed_prism_guard import BranchExtension
from check_both_physical_signs_of_the_guarded_prism_replacement import two_taps
from check_component_branches_of_the_signed_prism_guard import forward
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_signed_gate_recovery_for_qhorn_prism_markers import branch_measure
from check_the_guarded_split_twice_at_the_numbered_prism_marker import bill
from packed_numbered_prism_three_cycle_inputs import PackedReader, emit_series
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard, chart
from two_constant_words_at_the_signed_prism_marker import (
    ConstantPair, certified_coin, equality, flips, lift7, mixed, seven)


def ok(v, rows):
    return all(any(v[abs(x)-1] == (x>0) for x in row) for row in rows)


def check(n, rows, regular):
    assert len(set(frozenset(map(abs,c)) for c in rows)) == len(rows)
    assert all(len(c) == len(set(map(abs,c))) == 3 and min(c) < 0 < max(c) for c in rows)
    incidence = Counter(abs(t) for c in rows for t in c)
    assert set(incidence) == set(range(1,n+1))
    assert set(incidence.values()) == {regular}
    seen = {1}
    while True:
        old = len(seen)
        for c in rows:
            if any(abs(t) in seen for t in c):
                seen.update(map(abs,c))
        if old == len(seen):
            break
    assert len(seen) == n


def small():
    cases = 0
    for n in range(5,17):
        f = tuple(equality(list(range(1,n+1))))
        check(n,f,6)
        for v in product((0,1),repeat=n):
            assert ok(v,f) == (sum(v) in (0,n))
            cases += 1
    print("cycle words", cases)
    tests = 0
    for count in range(9):
        f = tuple(product([1,-1],[2,-2],[3,-3]))[:count]
        for k in (1,2,3):
            n,g = mixed(3,f,k)
            N,G,bank = seven(3,f,k)
            check(N,G,7)
            seen = set()
            for v in product((0,1),repeat=n):
                if not ok(v,g):
                    continue
                assert ok(lift7(bank,v),G)
                if v[0] == v[1]:
                    assert len(set(v)) == 1
                else:
                    assert v[:2] == (0,1)
                    signals = v[2:8:2]
                    assert all(x != y for x,y in zip(signals,v[3:8:2],strict=True))
                    assert ok(signals,f)
                    seen.add((signals,v[8:]))
                tests += 1
            assert len(seen) == (8-count) << k
    print("accepted mixed words and replicated words",tests)
    # Poorer degree, many individually legal moves. Try signed and permuted instances.
    draws = 0
    rng = Random(1729)
    for n in range(3,13):
        for _ in range(12):
            cells = []
            used = Counter()
            for j in range(4*n):
                c = rng.sample(range(1,n+1),3)
                if max(used[x] for x in c) >= 5:
                    continue
                used.update(c)
                s = rng.choice([1,-1])
                cells.append((s*c[0],-s*c[1],-s*c[2]))
            w = sum(ok(v,cells) for v in product((0,1),repeat=n))
            cubes = tuple(flips(n,cells))
            for b,free in enumerate(cubes):
                for z in product((0,1), repeat=len(free)):
                    v = [b]*n
                    for i,t in zip(free,z,strict=True):
                        v[i-1] ^= t
                    assert ok(v,cells)
                    draws += 1
            k = max(map(len,cubes))
            assert 66*k >= n
            p = certified_coin(n,k)
            assert abs(p.probability()-Fraction(w,1+w))+Fraction(1,1<<(n+4)) <= p.error
    print("legal independent moves",draws)
    for n in range(1,150):
        for k in range(n+1):
            p = certified_coin(n,k)
            assert p.error < Fraction(1,6)
            if 66*k >= n:
                assert p.error < Fraction(1,8)
                assert p.error < Fraction(1,1 << k)


def control(changed):
    f = tuple(equality([1,2,3,4,5]))
    if changed:
        f = ((-f[0][0],*f[0][1:]),*f[1:])
    return f


def selection(rec,g,bits):
    sel = g.lift(g.default if bits is None else g.complete(bits))
    t = len(rec.triples)//3
    assert len(sel)==t
    for j in range(3):
        assert len({rec.triples[i][j] for i in sel}) == t
    assert ((rec.marker in sel)^rec.inverted) == (bits is not None)
    return sel


def numbered():
    for changed,inv in product((False,True),repeat=2):
        f = control(changed)
        r = forward(5,f,inv)
        g = SignedGuard(r,allow_rail_first=True)
        values = [v for v in product((0,1),repeat=5) if ok(v,f)]
        assert len(values)==2+2*changed
        full = {selection(r,g,v) for v in [None]+values}
        assert len(full)==1+len(values)
        print("five names, sign change and polarity",changed,inv,len(r.triples),
              branch_measure(r),len(values))
    for changed in (False,True):
        f = tuple(product([1,-1],[2,-2],[3,-3]))
        if changed:
            f = (f[1],*f[1:])
        n,rows,bank = seven(3,f,1)
        check(n,rows,7)
        r = forward(n,rows,changed)
        g = SignedGuard(r,allow_rail_first=True)
        assert g.clauses == tuple(tuple(sorted(c,key=abs)) for c in rows)
        m,p = mixed(3,f,1)
        witness = [lift7(bank,v) for v in product((0,1),repeat=m) if ok(v,p)]
        assert len(witness)==2+2*changed
        assert len({selection(r,g,v) for v in [None]+witness})==1+len(witness)
        assert max(map(len,flips(n,g.clauses)))==0
        try:
            chart(n,g.clauses)
        except ValueError as err:
            assert "outside q-Horn" in str(err)
        else:
            raise AssertionError("q-Horn chart found")
        try:
            BranchExtension(g)
        except ValueError as err:
            assert "no balanced variable" in str(err)
        else:
            raise AssertionError("branching was enough")
        print("regular input, sign change, old sites, rows, labels, marks",
              changed,n,len(rows),len(r.triples),len(witness), flush=True)

def thermal(rec,n,rows,inv,rng):
    assert rec.inverted==inv
    obj = ConstantPair(rec)
    assert obj.g.n == n
    words = [v for v in product((0,1),repeat=n) if ok(v,rows)]
    w = len(words)
    original = (w,1) if inv else (1,w)
    masses = rec.floor_counts(original)
    assert masses == (rec.unit*rec.fiber.lift_count,rec.unit*rec.fiber.lift_count*w)
    # Work in floor units to avoid normalizing two huge rational endpoints.
    p = obj.coin.probability()
    assert rec.law.q < Fraction(1,1 << (rec.law.N+2000))
    assert abs(p-Fraction(w,1+w))+Fraction(1,1<<2000) <= obj.coin.error < Fraction(1,8)
    for bits in (1,16):
        assert set(obj.refined(bits,Random(952+bits))) <= {0,1}
    selected = []
    for v in [None]+words:
        sel = selection(rec,obj.g,v)
        z = rec.lift(sel,rng)
        i,j,phase = rec.fiber.output
        assert (((z>>i)^(z>>j)^phase)&1) == (v is not None)
        selected.append(sel)
    assert len(set(selected))==1+w
    print("tap, logical sites, lift exponent, marked words, free, mean, bound, pair",
          inv,rec.law.N,rec.fiber.lift_count.bit_length()-1,w,tuple(map(len,obj.cubes)),p,
          obj.coin.error,obj.draw(rng),flush=True)
    return selected


def bundle(inv):
    n,rows = 3, ((1,-2,3),)
    program = two_taps(n,rows,0,inv)[0]
    job,reader,obs,tap = carrier(program)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.unit == job.ground_factor
    print("mixed proper triple",program.m,len(obs),tap,flush=True)
    thermal(rec,n,rows,inv,Random(419))


def physical(side):
    # The one-bit control attains the exact two constant words. Flatten drops
    # the tautology. Nonempty mixed proper clauses are tested separately.
    f = ((1,-1),)
    programs = [two_taps(1,f,0,b)[0] for b in (False,True)]
    assert {p.m for p in programs} == {63}
    clauses,pins,series = emit_series(programs,side,713055)
    reader = PackedReader(clauses)
    rng = Random(55891)
    print("layout, rows, pins, 16 times cutoff",side,len(clauses),len(pins),
          45*reader.n*(7*(2*reader.n+31)+6)//2,flush=True)
    for g,(obs,tap) in zip(programs,series,strict=True):
        rec = ReceivedJoin(reader,pins,obs,tap)
        sols = thermal(rec,1,f,g.inverted,rng)
        print("tap, observed, floor, cost before and after repair",
              tap,len(obs),int(g.inverted),
              bill(reader,rec,obs,tap,pins,sols[int(g.inverted)],rng),flush=True)


if __name__=="__main__":
    if "--small" in argv:
        small()
    if "--numbered" in argv:
        numbered()
    if "--bundles" in argv:
        bundle(False)
        bundle(True)
    if "--physical" in argv:
        physical(False)
        physical(True)
