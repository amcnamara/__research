"""Same-lane receiver marks, native pin charges and simultaneous old/new clock controls."""

from fractions import Fraction as F
from itertools import product
from random import Random

from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph, pin_rows
from longer_receiver_runs_in_the_native_split_walk import (
    arm_rows, curve, donor_lifetime, protected_pin_bonus)
from receiver_cycles_in_the_native_split_walk import minimum_extension, receiving_cycles
from repairing_printed_failed_clauses import failed
from walking_after_mandatory_occurrence_splitting import SplitRows


def covered(anchor,length):
    return sum(1<<((anchor+j)%7) for j in range(length))


def literal_extensions():
    checks = 0
    for inlet in (3,4,5,6):
        for limit in (1,4,7):
            for length in range(1,limit+1):
                required = covered(inlet,length)
                terminal = (inlet+length-1)%7
                for x in range(128):
                    if x&required != required:
                        continue
                    for j in range(7):
                        successor = (j+1)%7
                        active = x>>j&1 and not x>>successor&1
                        for up in (False,True):
                            y = x^((1<<successor) if up else (1<<j)) if active else x
                            after = length
                            if j==terminal:
                                if up and length<limit:
                                    after += 1
                                if not up and length<7:
                                    after -= 1
                            assert covered(inlet,after)&y==covered(inlet,after)
                            checks += 1
                    for j in range(3):
                        for fires in (False,True):
                            y = x & ~(1<<j) if fires else x
                            at = (j-inlet)%7
                            after = min(length,at)
                            assert covered(inlet,after)&y==covered(inlet,after)
                            checks += 1
    for tail,x,y,mark in product((0,1),(0,1),(0,1),(0,1,2)):
        heads = [x,y]
        if tail and not any(heads) and mark:
            heads[mark-1] = 1
        if tail and mark:
            chosen = next(j for j,v in enumerate(heads) if v)
            assert heads[chosen]==1
        checks += 1
    return checks


def digons(k):
    if k%2 or k<6:
        raise ValueError("expected at least three pairs")
    return ([(p,k+(p+2)%k) for p in range(k)]+[(p,k+(p+4)%k) for p in range(k)]
            +[(k+i,i) for i in range(k)]+[(k+i,i^1) for i in range(k)])


def pin_controls():
    checks = 0
    for x,y,a,b,d in product(range(2),repeat=5):
        word = [x,y,a,b,d]
        assert sum(failed(row,word) for row in pin_rows(1,2,3,4,5)) >= int(bool(x or y))
        checks += 1
    rng = Random(612845)
    literal_rows = 0
    for k in (6,12,24,60):
        arcs = digons(k)
        cycles = receiving_cycles(k,arcs)
        model = SplitRows(frontend(k,arcs))
        masks = {q:(0,0) for q in range(k,2*k)}
        pins = set(range(0,k,6))
        for p in pins:
            masks[k+(p^1)] = (0,128)
        old,score = minimum_extension(k,arcs,model,masks)
        assert sum(failed(row,old) for row in model.printed)==score==len(pins)
        additions = protected_pin_bonus(k,arcs,cycles,masks,pins)
        assert len(additions)==len(pins)
        true = [0]*model.sites
        for p in pins:
            fiber = model.fibers[2*p+1]
            for j in (0,6):
                true[fiber[j]-1] = 1
        for j in range(model.clones,model.sites):
            true[j] = rng.randrange(2)
        assert sum(failed(row,true) for row in model.printed)==score+len(additions)
        literal_rows += 2*len(model.printed)
    # Distinct potential source tracks are disjoint from both empty Q edges of the priced digon.
    for k in (6,8,16,24,32):
        for arcs in [digons(k),*[oriented_graph(k,rng) for _ in range(4)]]:
            source = {p:q for q,p in arcs[3*k:]}
            donor = {q:p for p,q in arcs[:k]}
            for cell in receiving_cycles(k,arcs):
                if len(cell)==2:
                    assert len(set(cell)|{source[donor[q]] for q in cell})==4
                    checks += 1
    return checks,literal_rows


def improvement():
    smallest = large = gain = F(1)
    old = F(0)
    count = 0
    for t,d,l,b,h in curve():
        if t>=45:
            smallest,large,gain = min(smallest,d),min(large,l),min(gain,b)
            count += 1
        if t>=48:
            old = max(old,h)
    assert smallest > F(50097,100000) and large > F(50638,100000)
    assert gain > F(1228,100000) and old < F(4989,10000)
    return count,*map(float,(smallest,large,gain,old))


def spectral_certificate():
    rows = arm_rows(0,(7,7),24)
    assert all(sum(c for _,c in row)==24 for row in rows)
    reached = {len(rows)-1}
    while True:
        new = reached|{i for i,row in enumerate(rows) if i%64 and any(j in reached and c for j,c in row)}
        if reached==new:
            break
        reached = new
    assert len(reached)==4032
    count,lo,hi = donor_lifetime()
    assert count==144 and F(90093129616,10**9)<lo<=hi<F(90093129617,10**9)
    assert 1-60/lo > F(1,3)
    return len(rows),len(reached),count,float(lo),float(hi)


if __name__ == "__main__":
    print("Actual lane/endpoint marks and pin controls",literal_extensions(),pin_controls(),flush=True)
    print("Full-run donor states, top accessibility and exact clock coefficient",spectral_certificate(),flush=True)
    print("Continuous windows, digon/long floors, pin gain and old upper",improvement(),flush=True)
