"""Literal expander ports, type certificates, pivot lower bounds and coupled physical readouts."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import comb
from random import Random

from certified_moment_bounds_for_edited_ordinary_clauses import anonymous_result,numbered_result
from check_recover_old_clauses_from_robust_reprints import print_rows
from hidden_population_symmetry_and_literal_majority import majority_result
from native_reprint_of_robust_matching_losses import raw_parity_rows,reprinted_clauses
from physical_truth_density_barrier import path_counts
from regular_path_scopes_for_adversarial_ternary_clauses import (
    colored_targets,coupled_clauses,expander_rows,homogeneous_type_bounds,parameter_bounds,
    pivot_discrepancy,powered_endpoints,regular_result,signed_types,singular_upper,typed_paths,
)
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import loss


def expander_controls():
    ports = 0
    for side,k in product((2,3,4), (1,2)):
        counts=path_counts(side,k)
        rows=[powered_endpoints(side,k,v) for v in range(side**2)]
        assert all(Counter(row)==check for row,check in zip(rows,counts))
        assert all(len({row[j] for row in rows})==side**2 for j in range(16**k))
        ports += sum(map(len,rows))
    small=[]
    p=3
    for v in range(3):
        for tag in range(p*p):
            small.append(set(colored_targets(tuple((v+j)%3 for j in range(3)),tag,p)))
    assert all(len(row)==9 for row in small)
    assert singular_upper(small,F(1,4096))<F(29,50)
    rows=list(expander_rows(2,1,17))
    d=16*17
    assert all(len(row)==len(set(row))==d for row in rows)
    col=Counter(i for row in rows for i in row)
    assert len(col)==len(rows) and set(col.values())=={d}
    power,lower=parameter_bounds(F(1,1<<46))
    assert F(19,20)**power<=F(1,1<<46)<F(19,20)**(power-1) and lower>=16**power
    return ports,d*len(rows),power


def cubic_controls():
    # Every one-particle coloring of three size-three types on a genuinely sparse neighbor grid.
    groups=[{0,1},{1,2},{0,2}]
    scopes=list(typed_paths(3,groups))
    assert len(scopes)==len(set(scopes))==12
    sigma=F(1,2)
    assert sigma<=singular_upper(groups,F(1,512))<=sigma+F(1,512)
    maximum=F(0)
    for bits in range(512):
        x=[(-1)**((bits>>i)&1) for i in range(9)]
        empirical=F(sum(x[i-1]*x[j-1]*x[k-1] for i,j,k in scopes),len(scopes))
        complete=F(sum(x[:3])*sum(x[3:6])*sum(x[6:]),27)
        maximum=max(maximum,abs(empirical-complete))
        assert abs(empirical-complete)<=2*sigma+sigma*sigma
    # The fixed power-256 proper walk still has enough room for both strict-YES rates.
    sigma=F(471,500)**256
    beta=6*sigma+3*sigma**2
    for rate,extra in ((F(3,10),0),(F(7,100),F(7,100))):
        margin=4*(1-rate)*(F(3,32)-extra-F(8,27)*rate-F(1,1<<25))
        assert margin>0 and F(48,1<<44)+36*beta<margin*margin
    return 512,maximum


def coupled_controls():
    rng=Random(50981)
    words=0
    for n in (1,2,4,7):
        literal=list(coupled_clauses([range(n)]*n))
        names=list(range(1,6*n+1))
        rng.shuffle(names)
        shuffled=[tuple(names[abs(v)-1]*(1 if v>0 else -1) for v in row) for row in literal]
        rng.shuffle(shuffled)
        shuffled=[tuple(rng.sample(row,3)) for row in shuffled]
        labels=signed_types(shuffled)
        assert sorted(Counter(labels.values()).values())==[n]*6
        result=homogeneous_type_bounds(shuffled)
        assert result is not None and result.lower==result.upper==n**3
        assert loss(shuffled,result.word)==n**3 and loss(shuffled,majority_result(shuffled).word)==2*n**3
        if n<=2:
            # Use packed forbidden corners to score all actual words independently.
            corners=[(sum(1<<(abs(v)-1) for v in row),sum(1<<(abs(v)-1) for v in row if v<0)) for row in shuffled]
            assert min(sum((x&m)==b for m,b in corners) for x in range(1<<(6*n)))==n**3
            words+=1<<(6*n)
    # Duplicates and edits can invalidate the sharp typed bracket. The generic fallback stays sound.
    changed=list(coupled_clauses([[0]]))
    changed.append(changed[0])
    got=regular_result(changed,3,pin_budget=0)
    assert got.lower==got.upper==1 and loss(changed,got.word)==1
    return words


def pivot_controls():
    count=0
    for d in range(1,13):
        exact=sum(abs(sum(signs)) for signs in product((-1,1),repeat=d))
        assert F(exact,d*(1<<d))==F(comb(2*(d//2),d//2),4**(d//2))
        count+=1<<d
    typed,global_bound=pivot_discrepancy(30,60)
    assert typed>F(11,100) and global_bound>F(36,1000)
    arbitrary=(F(-2,7),F(4,9),F(5,13),F(-7,5))
    poly=lambda x:sum(c*x**j for j,c in enumerate(arbitrary))
    odd=lambda x:(poly(x)-poly(-x))/2
    assert (8*odd(F(1,2))-odd(F(1)))/3==arbitrary[1]
    return count,typed,global_bound


def duplicate_control():
    positions=range(9)
    coincident=0
    disjoint=0
    for a,b in combinations(positions,2):
        coincident+=int(a//3==b//3)
    assert F(coincident,comb(9,2))==F(2,8)
    for choice in combinations(positions,3):
        disjoint+=int(len({i//3 for i in choice})==1)
    assert F(disjoint,comb(9,3))==F(3,comb(9,3))
    return coincident,disjoint


def physical_controls():
    old=list(coupled_clauses([[0]]))
    lift=RobustMatchingLift(old,13)
    args=dict(solver=regular_result,pin_budget=0)
    first,interval,mid=numbered_result(raw_parity_rows(lift),3,**args)
    assert first.method=="checked homogeneous path tables" and first.lower==first.upper==1 and mid==sum(interval)/2
    print("coupled numbered rows",4*len(lift.base),flush=True)
    for dec,unsigned in ((False,True),(True,False)):
        stream=print_rows(reprinted_clauses(lift),2*lift.fibers,dec,117,unsigned)
        result,interval,mid=anonymous_result(stream,3,**args)
        assert result.method==first.method and result.lower==result.upper==1 and mid==sum(interval)/2
        print("coupled microscopic rows, true interval width",4*(25 if dec else 19)*4*len(lift.base),
              float(interval[1]-interval[0]),flush=True)


if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("--physical",action="store_true",help="also stream both complete coupled microscopic prints")
    args=ap.parse_args()
    print("base ports, simple lifted arcs, precision power",expander_controls())
    print("sparse walk words and maximum cubic error",cubic_controls())
    print("all coupled literal words",coupled_controls())
    print("matching sign patterns and two pivot bounds",pivot_controls())
    print("configuration position controls",duplicate_control())
    if args.physical:
        physical_controls()
