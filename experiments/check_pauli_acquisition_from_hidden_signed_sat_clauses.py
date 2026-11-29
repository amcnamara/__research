"""Test mod-four reconstruction and words inferred from signed clauses of hidden native prints."""

from itertools import combinations, product
from random import Random

from check_qubit_thresholds_for_classical_sat_rounding import forbidden_row, line_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from inferring_pauli_operators_from_signed_clause_parities import (
    evaluate_mod4, full_literal_parities, infer, passing_printed_word, passing_word, selected_literal_parities,
    solve_mod4, symplectic_generators, verify,
)
from rounding_named_pauli_clause_measurements import lines, ordinary_loss, symplectic, y_count
from synthesizing_pauli_clause_updates import mod_four


def algebra_controls():
    rng=Random(27158)
    cases=systems=0
    for n in range(1,6):
        for _ in range(90):
            rows=[(rng.randrange(1<<n),rng.randrange(1<<n),rng.randrange(4)) for _ in range(rng.randrange(7))]
            witness=solve_mod4(rows)
            dense=[[((a>>j)&1)+2*((b>>j)&1) for j in range(n)]+[t] for a,b,t in rows]
            assert (mod_four(dense,n) is None)==(witness is None)
            found=any(all(evaluate_mod4((a,b),l,h)==t for a,b,t in rows)
                      for l,h in product(range(1<<n),repeat=2))
            assert bool(witness is not None)==found
            if witness:
                assert all(evaluate_mod4((a,b),*witness)==t for a,b,t in rows)
            cases+=1
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            rows=[0]*n
            for j,(u,v) in enumerate(pairs):
                if mask>>j&1:
                    rows[u]|=1<<v
                    rows[v]|=1<<u
            k,gens=symplectic_generators(rows)
            assert all(symplectic(gens[i],gens[j],k)==(rows[i]>>j)&1 for i,j in pairs)
            systems+=1
    return cases,systems


def presentations():
    results=[]
    for k in (2,3,4):
        old=line_rows(lines(k))
        rels=full_literal_parities(old)
        for real in (False,True):
            width,field=infer(old,real=real)
            assert (k<=width<=k+real) and verify(old,rels,width,field)
            assert not real or all(y_count(p,width)%2==0 for p,_ in field.values())
            results.append((len(old),width))
    # A satisfying input on which selecting the full literal parity contradicts itself.
    old=[(1,2,3),(-1,2,3)]
    assert infer(old) is None
    rels=selected_literal_parities(old,[2,2])
    w,f=infer(old,rels)
    assert w==0 and verify(old,rels,w,f) and not ordinary_loss(old,passing_word(old,Random(1),masks=[2,2]))
    return results


def grid_clauses(side):
    base=list(lines(2))
    designated={p:next(l for l in base if p in l[:3]) for p in range(1,16)}
    def name(i,p):
        return 15*i+p
    plant={name(i,p):(i&p).bit_count()%2 for i in range(side**2) for p in range(1,16)}
    rows=[]
    def add(scope,r):
        witness=sum(plant[v]<<j for j,v in enumerate(scope))
        omit=witness if witness.bit_count()%2!=r else witness^1
        rows.extend(forbidden_row(scope,w) for w in range(8) if w!=omit and w.bit_count()%2!=r)
    for i in range(side**2):
        for a,b,c,r in base:
            add(tuple(name(i,p) for p in (a,b,c)),r)
        for j in (i+1 if i%side<side-1 else i,i+side if i//side<side-1 else i):
            if i==j:
                continue
            for p,(a,b,c,r) in designated.items():
                add(tuple(name(j if x==p else i,x) for x in (a,b,c)),r)
    assert not ordinary_loss(rows,plant)
    return rows


def actual_words():
    out=[]
    for side in (4,8):
        raw=grid_clauses(side)
        rng=Random(61704+side)
        names=list(range(1,15*side**2+1))
        rng.shuffle(names)
        rekey={i+1:v*rng.choice((-1,1)) for i,v in enumerate(names)}
        old=[tuple(rekey[abs(v)]*(1 if v>0 else -1) for v in r) for r in raw]
        rng.shuffle(old)
        width,field=infer(old)
        assert width==2 and verify(old,full_literal_parities(old),width,field)
        word=passing_word(old,rng)
        count=ordinary_loss(old,word)
        assert 4*count>=9*side**2 and 32*count<3*len(old)
        native=[]
        if side==4:
            for decorated in (False,True):
                _,_,blocks=print_native(old,decorated)
                hidden,_=transformed([r for b in blocks for r in b],rng)
                answer=passing_printed_word(hidden,rng)
                assert answer is not None
                f=ordinary_loss(hidden,answer)
                assert 4*f>=9*side**2 and 32*f<3*len(old)
                native.append((len(hidden),f))
        out.append((side,len(old),count,native))
    return out


if __name__=="__main__":
    print("Brute mod-four systems and all alternating forms through five generators",algebra_controls())
    print("Recovered finite line presentations (ordinary clauses, emitted real/complex qubits)",presentations())
    print("Grid side, raw clauses, recovered losses and literal hidden native scores",actual_words())
