"""Check acquired quadratic phases, actual prefix errors and raw words at full collision mass."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

from check_returned_two_phase_words_on_received_sat_formulas import literal_check, old_probe, permuted, raw_digest
from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes
from forward_projected_words_after_two_sat_phase_tables import ForwardProjectedRows
from quantum_source_fingerprint import character, fwht
from reading_projected_phase_words_with_quadratic_collision_rows import ExceptionalProjectedReader, QuadraticRow
from received_projected_sat_words_on_hidden_and_large_fibers import (
    ReceivedProjectedFormula, ReceivedTwoAddressFormula, projected_formula, two_address_formula,
)
from ternary_stars_binary_gauss import binary_phase


def acquire_quadratics():
    rng=Random(359611)
    rows=coeffs=0
    for n in (2,4,6,8):
        masks=[0]+[1<<i for i in range(n)]+[(1<<i)|(1<<j) for i,j in combinations(range(n),2)]
        for _ in range(48):
            terms={m for m in masks if rng.getrandbits(1)}
            def bit(x):
                return binary_phase(terms,x)
            exact=fwht(1-2*bit(x) for x in range(1<<n))
            try:
                model=QuadraticRow(n,bit)
            except ValueError:
                assert 0 in exact
                continue
            assert all((1<<(n//2))*model.dual(t)==v for t,v in enumerate(exact))
            y=rng.randrange(1<<n)
            for freq in range(1<<n):
                b=model.shift(freq)
                assert model.dual(y^b)==model.dual(y)*model.dual(b)*model.dual(0)*character(freq,y)
            coeffs+=len(exact)
            rows+=1
    # All low probes agree across this cubic violation of the global degree premise.
    quad=lambda x: ((x&3)==3)^((x&12)==12)
    bad=lambda x: quad(x)^((x&7)==7)
    assert all(quad(x)==bad(x) for x in range(16) if x.bit_count()<=2)
    assert fwht(1-2*quad(x) for x in range(16))!=fwht(1-2*bad(x) for x in range(16))
    print("nonsingular signed quadratic rows and exact dual phases",rows,coeffs,flush=True)


def run(width,a,b,kernel,seed,*,exact,damaged=False):
    raw=permuted(two_address_formula(width,a,b,kernel,corrupt=damaged),seed)
    rec=ReceivedTwoAddressFormula(raw)
    n=1<<width
    forward=ForwardProjectedRows(width,rec.first_bit,rec.second_bit)
    reader=ExceptionalProjectedReader(forward,rec.active,all_exceptional=True)
    beta=Fraction(1,8)
    target=((a^(a>>1))&1,b)
    labels=reader.labels(rec.projection,Fraction(1,2),beta,Fraction(1,8),Fraction(1,4),Random(905))
    assert target in labels
    reported={}
    for label in labels:
        cost,vals=rec.complete(label)
        assert cost==literal_check(raw,vals)
        assert label==target or cost>0
        reported[label]=cost
    assert reported[target]==int(damaged)
    parsed=old_probe(rec.core.base)
    _,direct=rec.core.complete(parsed)
    assert parsed==(a,b) and literal_check(raw,direct)==int(damaged)
    if exact:
        p=[rec._row(y)[0] for y in range(n)]
        cnt=Counter(p)
        assert set(cnt)==set(rec.active) and min(cnt.values())>1
        g=[[1-2*rec.first_bit(x,y) for x in range(n)] for y in range(n)]
        d=[[1-2*rec.second_bit(u,v) for v in range(n)] for u in range(n)]
        output=full_gate_amplitudes(g,d)
        def mass(law,word,parity):
            return sum(val**2 for (aa,bb),val in law.items()
                       if bb==word and (parity is None or ((aa&3).bit_count()%2)==parity))
        measured=target[0]^rec.offset
        assert mass(output,b,measured)==Fraction(1,2)
        assert max(v*v for v in output.values())==Fraction(1,n)
        errors=[]
        for word in (b,b^1):
            for report in (None,0,1):
                value=reader.chosen_prefix(word,[] if report is None else [3],
                                           report or 0,beta,Fraction(1,8),32768,Random(5130+word+(report or 0)))
                errors.append(abs(float(mass(output,word,report))-value))
        assert max(errors)<.025
        stale=None
        if rec.offset and cnt[0]==cnt[3]:
            d[3]=[-x for x in d[3]]
            wrong=full_gate_amplitudes(g,d)
            assert mass(wrong,b,measured)==0 and mass(wrong,b,measured^1)==Fraction(1,2)
            stale,stale_values=rec.complete((target[0]^1,b))
            assert stale==literal_check(raw,stale_values)>0
        print("actual terminal mass, largest full atom, mean enumerated-fiber rejection,",
              "max chosen-prefix error, wrong-sign return",Fraction(1,2),Fraction(1,n),
              Fraction(sum(v*v for v in cnt.values()),n),round(max(errors),8),stale,flush=True)
    print("all-collision received",width,len(raw),len(direct)-1,raw_digest(raw),
          "accepting parity, returned costs",target,sorted(reported.values()),
          "named first bits",forward.reads["named first bits"],"structural loss",literal_check(raw,direct),flush=True)


def ordinary_and_quadratic_on_one_file():
    width,a,b=8,185,154
    raw=permuted(projected_formula(width,a,b,[(-1,)]),218203)
    rec=ReceivedProjectedFormula(raw)
    fd=ForwardProjectedRows(width,rec.first_bit,rec.second_bit,clipped_row=rec.clipped_second)
    reader=ExceptionalProjectedReader(fd,(rec.core.tag,rec.core.tag|1),regular_bound=1)
    cut=Fraction(1,256)
    labels=reader.labels(rec.projection,Fraction(9,20),cut,Fraction(1,8),Fraction(1,5),Random(71801))
    target=((a^(a>>4))&15,b)
    assert target in labels
    for label in labels:
        score,word=rec.complete(label)
        assert score==literal_check(raw,word) and (score==0)==(label==target)
    n=1<<width
    g=[[1-2*rec.first_bit(x,y) for x in range(n)] for y in range(n)]
    d=[[1-2*rec.second_bit(u,v) for v in range(n)] for u in range(n)]
    output=full_gate_amplitudes(g,d)
    rows,_=rec.projection(b)
    errors=[]
    for j in (0,1,4):
        report=target[0]&((1<<j)-1)
        want=sum(val**2 for (aa,bb),val in output.items() if bb==b
                 and (aa^(aa>>4))&((1<<j)-1)==report)
        observed=reader.chosen_prefix(b,rows[:j],report,cut,Fraction(1,8),32768,Random(53711+j))
        errors.append(abs(float(want)-observed))
    assert max(errors)<.035
    print("mixed ordinary and quadratic true-prefix estimates",raw_digest(raw),[round(x,8) for x in errors],
          "verified costs",[rec.complete(z)[0] for z in sorted(labels)],flush=True)


if __name__=="__main__":
    acquire_quadratics()
    run(6,45,37,[(-1,)],73100,exact=True)
    run(8,158,115,[(-1,2)],87103,exact=True)
    run(6,45,37,[(-1,)],33405,exact=False,damaged=True)
    run(12,2935,3582,[(-1,2),(-3,4)],49095,exact=False)
    ordinary_and_quadratic_on_one_file()
