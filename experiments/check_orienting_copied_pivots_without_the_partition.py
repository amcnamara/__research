"""Test hidden duplicate blocks, a partition-free positive and the cost of incompatible orientations."""

from fractions import Fraction as F
from itertools import combinations,permutations,product
from math import comb
from random import Random

from check_even_exterior_marks_before_copy_smoothing import prototypes
from check_pivots_from_received_row_parities import labelled

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from exterior_pair_waves_before_pivot_repair import role_rows
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from interpolating_a_basis_of_the_original_pivot_parities import form_basis,insert,odd_target
from orienting_copied_pivots_without_the_partition import construct,construct_printed,profiles
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift


def twins():
    for copies in range(1,9):
        partitions = {min(choice,tuple(v for v in range(2*copies) if v not in choice))
                      for choice in combinations(range(2*copies),copies)}
        assert len(partitions)*2==comb(2*copies,copies)
        assert len(partitions)*2*(2*copies+1)>=2**(2*copies)
    return comb(16,8)//2


def signs(real):
    base = []
    for h in range(2):
        first = []
        for j in range(30):
            a,b = 2*j+1,2*j+2
            first.extend((a,-b if (j<15)^bool(h and not real) else b))
        if real and h:
            first[32] *= -1
        base.extend((first,[-v for v in first]))
    return base


def positive():
    rng = Random(1791)
    base = signs(True)
    # Adjacent base records are literal twins. The constructor gets neither refinement.
    base = [s for s in base for _ in range(2)]
    lift = SocketLift(base,120,240,rng=rng,by_sign=True)
    original = ordinary_rows(tuple(lift.materialize()))
    old,names = transformed(original,rng)
    grouped = role_rows(old)
    classes,signatures,dims = profiles(grouped)
    assert dims==(59,60)
    assert len(set(c for c,_ in classes.values()))==1 and len(set(signatures.values()))==60
    word,count = construct(old)
    assert count==1 and literal_score(old,word)==0
    _,ms,_,_ = form_basis(old)
    eq = {}
    assert not all(insert(eq,m,odd_target(r)) for m,r in zip(ms,old))
    total = 0
    for decorated in (False,True):
        _,_,blocks = print_native(original,decorated)
        received,_ = transformed([r for group in blocks for r in group],rng)
        del blocks
        full,count = construct_printed(received)
        assert count==1 and literal_score(received,full)==0
        total += len(received)
        del full,received
    return len(old),len(signatures),total


def opposed():
    rng = Random(27191)
    lift = SocketLift(signs(False),240,240,rng=rng,by_sign=True)
    original = ordinary_rows(tuple(lift.materialize()))
    common,_,dims = profiles(role_rows(original))
    assert dims==(59,60)
    assert len(set(common.values()))==1
    assert construct(original) is None
    losses = []
    # At each fixed common pivot orientation, the fifteen type pairs do not overlap.
    for negative in (False,True):
        total = 0
        for j in range(15*negative,15*(1+negative)):
            rows = [original[30*i+j] for i in range(len(lift.labels))]
            exts = sorted({abs(v) for _,a,b in rows for v in (a,b)})
            assert len(exts)==8
            total += min(sum(word[abs(a)]==(a<0) and word[abs(b)]==(b<0) for _,a,b in rows)
                         for z in product(range(2),repeat=len(exts)) for word in [dict(zip(exts,z))])
        losses.append(total)
    assert min(losses)>3*len(original)/32
    # The all-odd solution uses the two different planted orientations.
    honest = {v:0 for v in lift.graph if v>0}
    for i in range(len(lift.labels)):
        honest[abs(original[30*i][0])] = int(i//lift.copies>=2)
    assert all(sum(honest[abs(v)]^(v<0) for v in row)%2==1 for row in original)
    upper = F(2)*F(15,16)**2/15
    return len(original),losses,F(3*len(original),32),float(upper)


def complete_profiles():
    groups = prototypes()
    stars = [(a+(i,j),b+(k,l)) for a,b in product(groups[0]+groups[1],groups[2]+groups[3])
             for i,j,k,l in permutations(range(5),4)]
    rows,pivots = labelled(stars)
    source = {p:rows[2*i:2*i+2] for i,p in enumerate(pivots)}
    choices,signatures,dims = profiles(source)
    assert dims==(4,) and len(set(signatures.values()))==4
    return len(rows),len(set(c for c,_ in choices.values())),dims


if __name__=="__main__":
    print("Unordered equal refinements at eight copies per twin",twins())
    print("Full folded control rows, profiles and stable dimension",complete_profiles())
    print("Partition-free old clauses, exterior sites and both complete native scores",positive())
    print("Opposed-profile clauses, exact fixed-direction losses, cutoff and pre-entropy exponent",opposed())
