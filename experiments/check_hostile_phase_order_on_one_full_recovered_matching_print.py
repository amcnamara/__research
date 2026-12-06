"""Generate the six-cell adversarial numbering, run the anonymous receiver and score both native prints."""

from collections import Counter
from itertools import product
from random import Random

from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from check_the_received_matching_inverse_on_scrambled_fixed_phase_sat import connected_modules, scrambled_case
from check_the_ternary_phase_cap_on_the_recovered_matching_print import affine_rank_checks, test_incumbent
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image
from five_use_sat_with_the_received_majority_rainbow_gauge import fixed_block
from inverting_the_fifteen_copy_fixed_phase_matching_print import low_loss_word
from rounding_fixed_majority_phase_sat_by_signed_pair_correlations import fixed_phase_pass
from three_state_phases_from_unordered_signed_sat_prism_clauses import ordered_phases


def run(k=6):
    affine_rank_checks()
    tail=test_incumbent(k)
    shores,triples,solution=connected_modules(k)
    image=matching_image(shores,triples)
    pre=[]
    # Use the slot orders from the induced previous-reader tests on Z0 blocks.
    for e,(r,mapping) in enumerate(zip(image.source,image.names,strict=True)):
        b=fixed_block(len(r))
        counts=Counter(abs(x) for row in b.rows for x in row)
        for local in b.rows:
            if len(r)==2 and all(x>33 and counts[x]==2 for x in local):
                local=tuple(sorted(local,key=lambda v:len(set(b.phases[v-1]))))
            if all(x<0 and -x<=3**len(r) for x in local):
                local=local[0],local[2],local[1]
            pre.append(tuple(mapping[abs(x)-1]*(1 if x>0 else -1) for x in local))
    regular,copies=regularize_five(pre)
    assert len(regular)==195450*k
    def original(i,s,v):
        return copies[image.names[6*k+3*i][v-1],s,0]
    last=[original(*slot) for slot in tail]
    first=original(0,0,tail[0][2])
    assert len(set(last+[first]))==2*k+2
    n=len(copies)
    rng=Random(525135)
    forbidden=set(last+[first])
    names=[v for v in range(1,n+1) if v not in forbidden]
    rng.shuffle(names)
    labels=[0]*(n+1)
    for label,v in enumerate([first]+names+last,1):
        labels[v]=label
    flips=[0]+[rng.randrange(2) for _ in range(n)]
    def hide(x):
        return labels[abs(x)] * (-1 if (x<0)^flips[abs(x)] else 1)
    hidden=[tuple(map(hide,r)) for r in regular]
    # First two actual work rows have the same three names with opposite signs.
    obstruction=[[ (abs(y),int(x<0)) for x,y in zip(r,h,strict=True)]
                 for r,h in zip(regular[:2],hidden[:2],strict=True)]
    assert ordered_phases(obstruction)[0] is None
    phases=image.phases(solution)
    assert phases[image.names[6*k][tail[0][2]-1]]==0
    assert all(phases[image.names[6*k+3*i][v-1]]==0 for i,_,v in tail)
    del regular, copies, names, pre, image, phases, solution
    rng.shuffle(hidden)
    chart,selected,answer,price=low_loss_word(hidden)
    assert price==0 and sum(selected.values())==3*k
    details={}
    previous=fixed_phase_pass(hidden,record=details)
    assert details["entry"]=="constant" and boolean_score(hidden,previous)==1560*k
    print("full numbered",k,len(hidden),len(chart.gauge),len(chart.pieces),"fixed Gram",1560*k,flush=True)
    for tag,w,expected in (("matching inverse",answer,0),("signed majority/Gram",previous,1560*k)):
        for d in (False,True):
            score=complete_native(hidden,w,d)
            assert score[2]==expected
            print(tag,score,flush=True)


if __name__=="__main__":
    even=tuple(t for t in product((0,1),repeat=3) if sum(t)%2==0)
    scrambled_case(((0,1),)*3,even,None,60,525163)
    run()
