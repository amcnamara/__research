"""Check the block restriction and the accumulation of small readout errors on the actual question law."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

import numpy as np

from check_magic_square_rows_in_the_folded_pivot_test import (
    Formula, UNIT, ZERO, atoms, audit_rows, scope_and_missing, small_square, square_contexts,
)
from check_recovery_from_disagreeing_clause_tuple_answers import ring
from decoding_erased_three_and_five_label_sat_answers import omitted_rows
from decoding_old_witnesses_from_short_odd_outer_lists import clauses_by_component
from expanding_the_clause_walk_by_rewiring_unused_helpers import split_occurrences_on_expander


def square_blocks(copies):
    base=small_square(square_contexts())
    row_count=len(base.rows)*copies
    raw=[]
    operators=[None]
    bits=[None]
    for j in range(copies):
        offset=len(operators)-1
        raw.extend(tuple((abs(v)+offset)*(1 if v>0 else -1) for v in row) for row in base.rows)
        operators.extend(base.ops[1:])
        bits.extend(base.bits[1:])
    rows,groups=split_occurrences_on_expander(raw)
    target=Formula()
    target.rows=rows
    target.ops=[None]+[UNIT]*(6*row_count)
    target.bits=[None]+[0]*(6*row_count)
    for v,names in groups.items():
        for z in names:
            target.ops[z]=operators[v]
            target.bits[z]=bits[v]
    assert target.loss()==copies
    assert len(tuple(clauses_by_component(rows)))==1
    views=[]
    for j in range(copies):
        head=range(24*j,24*(j+1))
        local=[rows[r] for r in head]
        local.extend(rows[row_count+6*r+k] for r in head for k in range(6))
        assert len(local)==168 and len(tuple(clauses_by_component(local)))==1
        degree=Counter(abs(v) for row in local for v in row)
        assert Counter(degree.values())=={2:72,5:72}
        views.append(local)
    counts=Counter()
    if copies<=2:
        audit_rows(target,counts)
    else:
        for row in rows:
            scope,missing=scope_and_missing(row)
            assert atoms(tuple(target.ops[v] for v in scope))[missing]==ZERO
    degrees=Counter(abs(v) for row in rows for v in row)
    assert set(degrees.values())=={5}
    ratios=Counter()
    for local in views:
        local_degree=Counter(abs(v) for row in local for v in row)
        for row in local:
            for v in row:
                # Average the selected block with probability 1/copies.
                ratios[F(len(rows),copies*len(local))*F(5,local_degree[abs(v)])]+=1
    assert max(ratios)==F(25,7)
    return len(rows),len(views),dict(ratios),dict(counts)


def ghz_scan(cells):
    old=ring(cells)
    m=len(old)
    Q=m**3
    x={i:int((i-1)%3==0) for i in range(1,3*cells+1)}
    y={i:1-a for i,a in x.items()}
    assert not omitted_rows(old,x) and not omitted_rows(old,y)
    incident=defaultdict(list)
    for r,row in enumerate(old):
        for v in row:
            incident[abs(v)].append(r)
    # The local basis is tilted iff the first clause address is in the second half.
    pair_both=sum(F(sum(r>=m//2 for r in choices),5)**2 for choices in incident.values())/len(incident)
    delta=F(1,Q)-2*pair_both/(Q*Q)
    assert (1-F(2,Q))/Q <= delta <= F(1,Q)
    def scan(seed):
        order=list(range(Q))
        Random(seed).shuffle(order)
        prefixes=np.zeros(Q,dtype=np.int32)
        changes=0
        last=None
        for index in order:
            current=index//(m*m)>=m//2
            changes+=int(last is not None and last!=current)
            prefixes[index]=changes
            last=current
        powers=np.power(1-2/Q,np.arange(changes+1))
        total=0.
        for vs in product(incident,repeat=3):
            ids=[(a*m+b)*m+c for a,b,c in product(*(incident[v] for v in vs))]
            tape=prefixes[ids]
            # Probability that the two stored phases differ, averaged over all incident pairs.
            total+=np.mean((1-powers[np.abs(tape[:,None]-tape[None,:])])/2)
        return total/len(incident)**3
    results=[scan(s) for s in (4,11,104)]
    assert min(results)>.1
    return Q,float(delta),results


if __name__=="__main__":
    print("Exact Bell response and restricted densities on expanding square blocks",
          [square_blocks(q) for q in (1,2,100)])
    print("Fresh pair error and the full conditional error of three sequential tables",
          ghz_scan(2),ghz_scan(4))
