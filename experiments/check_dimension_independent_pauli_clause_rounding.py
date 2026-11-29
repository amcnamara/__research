"""Check weighted anticommuting-axis covers, affine conditional prices and literal native readouts."""

from itertools import combinations, product
from random import Random

from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores, line_rows
from check_the_width_cap_for_inferred_pauli_parities import ColorPresentation
from inferring_pauli_operators_from_signed_clause_parities import infer, passing_word
from rounding_an_almost_commuting_pauli_clause_table import complete_affine_word, cover_word
from rounding_named_pauli_clause_measurements import lines, ordinary_loss, symplectic, y_count


def direct_affine_comparisons():
    rng=Random(35064)
    tested=0
    for d in range(1,8):
        for _ in range(40):
            names=range(1,9)
            f={i:(rng.randrange(1<<d),rng.randrange(2)) for i in names}
            rows=[tuple(v*rng.choice((-1,1)) for v in rng.sample(names,3)) for j in range(12)]
            w,c=complete_affine_word(rows,f)
            law=[ordinary_loss(rows,{i:(a&seed).bit_count()%2^b for i,(a,b) in f.items()})
                 for seed in range(1<<d)]
            assert 8*sum(law)==len(law)*c and 8*ordinary_loss(rows,w)<=c
            tested+=len(law)
    return tested


def linked_axes(cells):
    width=2*cells
    def lift(p,i):
        a,b=divmod(p,4)
        return ((a<<(2*i))<<width)|(b<<(2*i))
    real=[l for l in lines(2) if all(y_count(p,2)%2==0 for p in l[:3])]
    records=[]
    operators={}
    def site(p):
        if p not in operators:
            operators[p]=len(operators)+1
        return operators[p]
    for i in range(cells):
        for a,b,c,r in real:
            records.append((site(lift(a,i)),site(lift(b,i)),site(lift(c,i)),r))
        x,y=lift(1,i),lift(2,(i+1)%cells)
        records.extend([(site(x),site(y),site(x^y),0)]*32)
    return line_rows(records),width,{v:(p,0) for p,v in operators.items()}


def wide_state_checks():
    results=[]
    for cells in (2,4,10):
        raw,q,ops=linked_axes(cells)
        word,eighths,cost,pack=cover_word(raw,q,ops)
        non_z=sum(bool(ops[abs(v)][0]>>q) for r in raw for v in r)
        # A product of three all-zero computational words gives delta=non_z/(6m).
        # 4delta<1-1/sqrt(2) follows from this strict rational lower bound for the latter.
        assert 4*non_z*7<2*(6*len(raw)) and 7*(1-2**-.5)>2
        assert 2*eighths<=cost and 32*ordinary_loss(raw,word)<3*len(raw)
        assert all(symplectic(p,q2,q) for p,q2,w in pack)
        native=hidden_scores(raw,word,4718) if cells==2 else []
        results.append((q,len(raw),non_z,cost,ordinary_loss(raw,word),native))
    return results


def inferred_controls():
    results=[]
    for n in (6,12,18,36):
        form=ColorPresentation(n,[(i,i+1) for i in range(1,n)],2)
        q,_=infer(form.clauses)
        word=passing_word(form.clauses,Random(5822))
        target=len(form.squares)
        assert q>5 and ordinary_loss(form.clauses,word)==target
        # A single nonzero wrong corner per context has the same selected full parity and a perfect zero word.
        thin=[next(r for r in line_rows([(*scope,t)]) if any(v<0 for v in r)) for scope,t in form.relations]
        assert not ordinary_loss(thin,dict.fromkeys(range(1,form.count+1),0)) and infer(thin)[0]==q
        results.append((q,target,len(form.clauses),len(thin)))
    return results


if __name__=="__main__":
    print("Exact constituent affine assignments compared",direct_affine_comparisons())
    print("Wide fields (qubits, clauses, off-Z occurrences, cover, lost, native)",wide_state_checks())
    print("Input-derived width, achieved exact loss, thick and planted thin clause counts",inferred_controls())
