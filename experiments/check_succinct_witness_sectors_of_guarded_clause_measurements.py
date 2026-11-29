"""Check exact state optimization with a classical control word and two residual Pauli qubits."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from sympy import Matrix, Poly, diag, sqrt, symbols, zeros

from check_magic_square_rows_in_the_folded_pivot_test import UNIT, atoms, guarded, scope_and_missing
from check_odd_right_labels_on_the_zero_noise_folded_sat_test import false
from check_seven_linear_filters_after_three_copy_erasures import noisy_dictator
from check_state_optimization_on_the_guarded_pauli_clauses import bell_geometry, pair_acceptance, printed_sites, promise_pair
from contextual_plane_relaxation import ZERO, scale, square_contexts
from expanding_the_clause_walk_by_rewiring_unused_helpers import split_occurrences_on_expander
from reading_simultaneous_classical_sectors_of_supplied_measurements import old_word_sectors


NEG=scale(-1,UNIT)


def sector_formula(rows,bits,contexts):
    return guarded(rows,contexts,old_word=dict(enumerate(bits,1)),scalar_satisfied_squares=True)


def local_prices():
    contexts=square_contexts()
    unit=sector_formula([(1,2,3)],(0,0,0),contexts)
    g=pair_acceptance(printed_sites(unit))
    ops,_,a,b=bell_geometry(g)
    total=sum(ops,zeros(64))/3
    parity=lambda i:(i//16) ^ ((i//4)%4) ^ (i%4)
    z=symbols('z')
    expected=Poly(z*z-6464*z+10439680,z)
    root=3232+32*sqrt(6)
    assert expected.eval(root).simplify()==0 and (1-root/3456-(7-sqrt(6))/108).simplify()==0
    for l in range(4):
        js=[i for i in range(64) if parity(i)==l]
        assert all(total[i,j]==0 for i in js for j in range(64) if parity(j)!=l)
        p=Poly((3456*total.extract(js,js)).charpoly(z).as_expr(),z)
        rem=p.exquo(expected)
        assert all(q.degree()==1 and -q.TC()/q.LC()<root for q,_ in rem.factor_list()[1])
    assert a==F(43,48) and b==F(8335,10368)
    assert min(g.eigenvals())==F(31,36) and min(g)>=0
    mixed=valid=triple=0
    for signs in product((-1,1),repeat=3):
        row=tuple((i+1)*signs[i] for i in range(3))
        bits=list(product((0,1),repeat=3))
        false_word=tuple(int(v<0) for v in row)
        active=bits.index(false_word)
        forms=[sector_formula([row],w,contexts) for w in bits]
        rows,_=split_occurrences_on_expander(forms[0].rows)
        blocks=[printed_sites(f) for f in forms]
        for i,field in enumerate(blocks):
            assert sum(o not in (UNIT,NEG) for o in field)==120*(i==active)
            for printed in rows:
                names,miss=scope_and_missing(printed)
                assert atoms(tuple(field[j-1] for j in names))[miss]==ZERO
                valid+=1
        pair_fixed={}
        for i,j in product(range(8),repeat=2):
            pair_fixed[i,j]=sum((a==UNIT and b==NEG) or (a==NEG and b==UNIT)
                                for a,b in zip(blocks[i],blocks[j]))
            hamming=sum(x!=y for x,y in zip(bits[i],bits[j]))
            if (i==active)!=(j==active):
                # Half the worst possible Pauli-pair price, every old-bit disagreement, and slack.
                assert F(pair_fixed[i,j],576)>=F(5,72)+F(hamming,24)+F(1,72)
        for labels in product(range(8),repeat=3):
            k=labels.count(active)
            dist=sum(x!=y for i,j in combinations(labels,2) for x,y in zip(bits[i],bits[j]))
            forced=F(sum(pair_fixed[i,j] for i,j in combinations(labels,2)),3*576)
            triple+=1
            if k==3:
                assert dist==forced==0 and pair_acceptance(blocks[active])==g
            elif k:
                assert forced>=F(dist,72)+F(5*k,324)+F(2,81)
                mixed+=1
            else:
                assert forced>=F(dist,72)
    return valid,triple,mixed


def entire_three_bit_matrices():
    old=[(1,2,3)]
    contexts=square_contexts()
    bits=list(product((0,1),repeat=3))
    forms=[sector_formula(old,w,contexts) for w in bits]
    rows,_=split_occurrences_on_expander(forms[0].rows)
    vectors=list(zip(*(printed_sites(f) for f in forms)))
    unique=list(dict.fromkeys(vectors))
    ops={key:diag(*(Matrix(4,4,h)/8 for h in key)) for key in unique}
    read=old_word_sectors(ops)
    all_words=set()
    for table,d,vec in read:
        word={i:table[v] for i,v in enumerate(vectors,1)}
        assert d==4 and not any(false(row,word) for row in rows)
        old_word=tuple(word[j] for j in (1,2,5))
        all_words.add(old_word)
    assert all_words==set(bits)-{(0,0,0)}
    native=noisy_dictator(rows,word)
    return len(read),len(unique),sum(d**3 for _,d,_ in read)**3,native


def count_fibers():
    result=[]
    for old in promise_pair():
        losses=Counter(sum(false(row,dict(enumerate(w,1))) for row in old) for w in product((0,1),repeat=9))
        result.append((min(losses),losses[min(losses)],losses[0],(64*losses[0])**3))
    assert result[0][2]==21 and result[1][2]==0
    return result


if __name__=="__main__":
    print("Numbered zero forbidden projectors, three-control prices and mixed controls",local_prices())
    print("Common words in full 32-dimensional measurements, field types, perfect three-copy dimension, native checks",
          entire_three_bit_matrices())
    print("Raw minima, optimizers, witnesses and perfect native-state dimensions",count_fibers())
