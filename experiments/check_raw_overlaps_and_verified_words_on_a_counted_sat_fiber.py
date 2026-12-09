"""Check prescribed distinct overlaps, old and new words, and the embedded gates on raw CNF."""

from fractions import Fraction
from itertools import product
from random import Random

from check_returned_two_phase_words_on_received_sat_formulas import literal_check,old_probe,permuted,raw_digest
from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from chosen_overlaps_on_sat_formulas_with_a_counted_fiber import ReceivedFiberFormula,joined_formula
from listing_two_phase_words_with_conditional_walsh_queries import ConditionalPhaseLists
from quantum_source_fingerprint import fwht


def truth_formula(table):
    """z0 is zero, and the arbitrary two-bit body on z1,z2 has the given truth table."""
    return [(-1,)]+[tuple(-j if (v>>(j-2))&1 else j for j in (2,3))
                    for v in range(4) if not (table>>v)&1]


def check_kernel(kernel,z):
    return int(all(any(((z>>(abs(v)-1))&1)==(v>0) for v in clause) for clause in kernel))


def complete_lists(received,expected):
    engine=ConditionalPhaseLists(received.width,received.first_bit,received.second_bit,
                                sparse_rows=received.sparse_row,l1_bounds=(1,1))
    outputs=engine.candidates(Fraction(1,2),Random(9671))
    ordinary=old_probe(received.base)
    records={}
    for word in sorted(outputs|{ordinary}):
        loss,values=received.complete(word)
        assert loss==literal_check(received.clauses,values)
        records[word]=loss
    assert expected in outputs and ordinary==expected
    return records


def small_count_reductions():
    count=words=0
    for coeff in range(16):
        kernel=truth_formula(coeff)
        a,b=3+coeff,(2*coeff+4)%32
        rows=permuted(joined_formula(5,a,b,kernel),20261209+coeff)
        read=ReceivedFiberFormula(rows)
        assert all(read.kernel_at(z)==check_kernel(kernel,z) for z in range(8))
        size=1<<read.width
        actual=coeff.bit_count()
        g=[[1-2*read.first_bit(x,y) for x in range(size)] for y in range(size)]
        d=[[1-2*read.second_bit(u,v) for v in range(size)] for u in range(size)]
        scaled=fwht(g[y][x] for x,y in product(range(size),repeat=2))
        h=read.tag*size
        pair=Fraction(scaled[h]*scaled[h+1]*d[read.tag][0]*d[read.tag][1],size**2)
        assert pair==actual**2==read.enumerated_scaled(read.tag,0)*read.enumerated_scaled(read.tag,1)
        direct=full_gate_amplitudes(g,d)
        assert direct[a,b]>=Fraction(3,4)-Fraction(2,size)
        records=complete_lists(read,(a,b))
        assert {w for w,c in records.items() if c==0}=={(a,b)}
        words+=len(records)
        count+=1
    print("arbitrary two-bit CNFs, fresh full-word comparisons, nonzero-displacement squares",
          count,words,[i*i for i in range(5)],flush=True)


def variance_case(width):
    size=1<<width
    a,b=size//3,(size//4+6)&~1
    rows=permuted(joined_formula(width,a,b,[(-1,)]),81062+width)
    read=ReceivedFiberFormula(rows)
    first=[read.sparse_row(True,y) for y in range(size)]
    p=[]
    for u in range(size):
        row=fwht(data.get(u,0) for data in first)
        p.append([c*(1-2*read.second_bit(u,v)) for v,c in enumerate(row)])
    assert sum(c*c for row in p for c in row)==size**2
    k=size//8
    assert p[read.tag][0]==p[read.tag][1]==k
    products=[row[v]*row[v^1] for row in p for v in range(size)]
    mean=Fraction(sum(products),size**2)
    second=Fraction(sum(x*x for x in products),size**2)
    variance=second-mean**2
    assert variance>=Fraction(2*k**4,size**2)-1
    witnesses=complete_lists(read,(a,b))
    assert witnesses[a,b]==0
    print("raw counted-fiber CNF",width,len(rows),len(read.complete((a,b))[1])-1,raw_digest(rows),
          "chosen overlap, nonzero-shift mean/variance, returned costs",k**2,mean,variance,
          sorted(witnesses.values()),flush=True)


def changed_gate_and_redundant_pin():
    width,a,b=5,13,22
    first,second=[ReceivedFiberFormula(permuted(joined_formula(width,a,b,[(v,)]),26257))
                  for v in (-1,1)]
    zero,w1=first.complete((a,b))
    again,w2=second.complete((a,b))
    assert not zero and not again and len(w1)==len(w2) and w1!=w2
    costs=(literal_check(first.clauses,w2),literal_check(second.clauses,w1))
    assert min(costs)>0
    bad=ReceivedFiberFormula(permuted(joined_formula(width,a,b,[(-1,)],corrupt=True),62353))
    records=complete_lists(bad,(a,b))
    assert min(records.values())==1
    raw,word=bad.complete((a,b))
    assert raw==literal_check(bad.clauses,word)==1
    print("changed gate words, stale losses, contradictory calibration",len(w1)-1,costs,raw,flush=True)


if __name__=="__main__":
    small_count_reductions()
    changed_gate_and_redundant_pin()
    for m in (5,6,8):
        variance_case(m)
