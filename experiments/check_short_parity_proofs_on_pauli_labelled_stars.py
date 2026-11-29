"""Replay short printed parity refutations, their address distribution and physical XOR masks."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_pivots_from_received_row_parities import faces, labelled, make_star
from check_sat_loss_at_five_row_junctions import print_native
from public_pauli_labels_on_folded_sat_stars import IndexedPauliLift
from short_parity_proofs_on_pauli_labelled_stars import (
    PrintedConflict, masked_equation, microscopic_rows, raw_preimage, target,
)
from rounding_named_pauli_clause_measurements import symplectic


def folded_conflict(laws, missing, coordinate, rng):
    graphs = [laws[missing,coordinate,side] for side in (1,2)]
    stars = [make_star((15,15),60,graphs,(),rng)]
    proof = []
    for side in (0,1):
        slot = 15*side
        _,left,right,_,first,second = stars[0][slot]
        proof.append((0,slot))
        middle = next(z for z in range(256) if (left,z) in graphs[side] and (z,right) in graphs[side])
        third,a,b = sorted(set(range(60)) - {first,second})[:3]
        u,v = rng.choice(list(graphs[1-side]))
        common = (1-side,u,v,graphs[1-side][u,v][0],a,b)
        for x,y,i,j in ((left,middle,first,third),(middle,right,third,second)):
            row = (side,x,y,graphs[side][x,y][0],i,j)
            star = make_star((15,15),60,graphs,(row,common),rng)
            proof.extend(((len(stars),star.index(row)),(len(stars),star.index(common))))
            stars.append(star)
    clauses,_ = labelled(stars)
    return clauses,proof


def sum_equations(equations):
    boundary = set()
    phase = 0
    for sites,bit in equations:
        boundary.symmetric_difference_update(sites)
        phase ^= bit
    return boundary,phase


def actual_numbered_proofs():
    rng = Random(203)
    laws = faces()
    counts = Counter()
    for missing,position in product(range(1,6),range(3)):
        clauses,old = folded_conflict(laws,missing,position,rng)
        assert sum_equations(masked_equation(clauses[30*s+j],7) for s,j in old) == (set(),1)
        for width in (2,4,12,35):
            for corrupted in ([False,True] if position==0 and width==4 else [False]):
                received = list(clauses)
                if corrupted:
                    p,x,y = received[0]
                    received[0] = p,x,-y
                lift = IndexedPauliLift(received,width)
                construction = PrintedConflict(lift,old,rng)
                records = construction.build()
                touched = {(block,address) for block,address,slot in records}
                stars = {key:lift.star(*key) for key in touched}
                ordinary = [stars[b,a][j] for b,a,j in records]
                expected = (set(),int(not corrupted))
                assert sum_equations(masked_equation(row,7) for row in ordinary) == expected
                switches = sum(target(received[30*s+j]) for s,j in old)
                assert len(records) == (3 if width>=4 else 1)*(20+56*switches)
                if not corrupted:
                    assert len(records) <= (1572 if width>=4 else 524)
                counts["ordinary rows"] += len(records)
                counts["odd conflicts" if not corrupted else "even controls"] += 1
                for decorated in (False,True):
                    full = []
                    for record,source in zip(records,ordinary):
                        translated = microscopic_rows(lift,record,decorated)
                        projected = [masked_equation(row,mask) for _,row,mask in translated]
                        assert sum_equations(projected) == masked_equation(source,7)
                        full.extend(projected)
                    assert sum_equations(full) == expected
                    counts["microscopic masked rows"] += len(full)
    return counts


def numbered_printer_control():
    # This input is small enough to materialize every refined and microscopic row.
    lift = IndexedPauliLift([(1,2,3),(-1,4,-5)],1)
    source = [row for a in range(lift.repeats) for row in lift.star(0,a)]
    checks = 0
    for decorated in (False,True):
        _,_,blocks = print_native(source,decorated)
        native = [row for block in blocks for row in block]
        stride = 7 if decorated else 5
        masks = ([7,7,7,7,4]+([5,5] if decorated else []))*3 + [3]*4
        for a,j in product(range(lift.repeats),range(2)):
            chosen = microscopic_rows(lift,(0,a,j),decorated)
            assert [number%len(masks) for number,_,_ in chosen] == [0,stride,2*stride,3*stride]
            for number,row,mask in chosen:
                assert (native[number],masks[number%len(masks)]) == (row,mask)
                checks += 1
    try:
        PrintedConflict(lift,[(0,0)],Random(91)).build()
    except ValueError as exc:
        assert "two qubits" in str(exc)
    else:
        raise AssertionError("The width-one control admitted a contextual square")
    return len(source),checks


def address_distribution():
    # Enumerate the raw projection multiplicity. At width two, enumerate the
    # full symplectic group by the two ordered hyperbolic pairs of a frame.
    examined = 0
    for width in (2,3,4):
        n = 4**width
        regular = 0
        for p,raw in product(range(n),repeat=2):
            d = 1<<width
            dual = ((p&(d-1))<<width)|(p>>width)
            axis = raw ^ ((dual & -dual) if symplectic(p,raw,width) else 0)
            regular += p!=0 and axis not in (0,p)
            assert not symplectic(p,axis,width)
            examined += 1
        assert Fraction(regular,n*n) == Fraction((n-1)*(n-4),n*n)
    width = 2
    orbit = Counter()
    for x,z,u,v in product(range(1,16),repeat=4):
        if (symplectic(x,z,width) and symplectic(u,v,width)
                and not any(symplectic(a,b,width) for a,b in product((x,z),(u,v)))):
            orbit[x,u] += 1
    assert sum(orbit.values()) == 720
    assert len(orbit)==90 and set(orbit.values())=={8}
    class FixedBit:
        def __init__(self, bit):
            self.bit = bit
        def getrandbits(self, _):
            return self.bit
    preimages = 0
    for p in range(1,16):
        for a in range(16):
            if symplectic(p,a,width):
                continue
            for sign in (0,1):
                supplied = {raw_preimage((a,sign),p,width,FixedBit(b)) for b in (0,1)}
                d=1<<width
                dual=((p&(d-1))<<width)|(p>>width)
                expected = {2*raw+sign for raw in range(16)
                            if (raw ^ ((dual&-dual) if symplectic(raw,p,width) else 0))==a}
                assert supplied == expected and len(supplied)==2
                preimages += 1
    return examined,len(orbit),sum(orbit.values()),preimages


if __name__ == "__main__":
    print("Literal contradictions and signed controls",dict(actual_numbered_proofs()))
    print("Materialized old rows and checked microscopic addresses",numbered_printer_control())
    print("Raw axis addresses, regular orbit, symplectic frames, signed preimage pairs",
          address_distribution())
