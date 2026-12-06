"""Test cardinality saturation on literal three-shore inputs and on both complete SAT verifiers."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import element_scopes, matching_image
from inverting_the_fifteen_copy_fixed_phase_matching_print import low_loss_word
from reading_mixed_matching_sat_by_the_total_shore_size import counted_selection


def paths(k, protect=False):
    incidence=defaultdict(dict)
    def element(side, local, *triples):
        for v in triples:
            assert side not in incidence[v]
            incidence[v][side]=local
    for i in range(k):
        for j in range(6):
            element(j%3,3*i+j//3,(i,j),(i,j+1))
        for c, (yes,z1,z2) in enumerate(((5,2,6),(3,0,6),(1,0,4))):
            neighbor=((i+1)%k,z2) if c==0 else (i,z2)
            element(c,3*i+2,(i,yes),(i,z1),neighbor)
    groups=[list(range(3*k)) for _ in range(3)]
    if protect:
        for i in range(k):
            for c in range(3):
                for s in range(3):
                    label=3*k+3*i+s
                    groups[c].append(label)
                element(c,3*k+3*i,(i,7),(i,8+c))
                leaves=[(i,8+j) for j in range(3) if j!=c]
                element(c,3*k+3*i+1,*leaves[:1])
                element(c,3*k+3*i+2,*leaves[1:])
            incidence[i,11]={0:3*k+3*i+1,1:3*i,2:3*i}
    triples=tuple(tuple(incidence[v][c] for c in range(3)) for v in sorted(incidence))
    return tuple(map(tuple,groups)), triples


def measured(shores,triples,cap=0):
    rows=element_scopes(shores,triples)
    side={i:s for i,s in enumerate(s for s,shore in enumerate(shores) for _ in shore)}
    detail={}
    out=counted_selection(dict(enumerate(rows)),side,maximum_slack=cap,record=detail)
    return rows,out,detail


def exact_controls():
    shores=((0,1),)*3
    all_triples=tuple(product((0,1),repeat=3))
    cases=slack_one=tight_no=0
    for size in range(1,9):
        for triples in combinations(all_triples,size):
            if any(sum(t[s]==v for t in triples)>3 for s,v in product(range(3),(0,1))):
                continue
            rows,out,detail=measured(shores,triples,cap=10)
            optimum=any(all(sum(bits[v] for v in r)==1 for r in rows)
                        for bits in product((0,1),repeat=size))
            assert optimum==(out is not None)
            if out is not None:
                assert all(sum(out[v] for v in r)==1 for r in rows)
            slack_one += detail.get("slack")==1
            tight_no += detail.get("slack")==0 and not optimum
            cases+=1
    control=((0,0,0),(1,1,1),(0,1,0),(1,0,1),(0,0,1))
    _,out,d=measured(shores,control)
    assert out is not None and d["slack"]==0 and d["isolated"]==d["tied"]==1
    assert out[4]==0
    for k in (1,2,7,64):
        for star in (False,True):
            s,t=paths(k,star)
            rows,out,d=measured(s,t)
            assert out is not None and all(sum(out[x] for x in row)==1 for row in rows)
            assert (d["sites"],d["shore"],d["imbalance"],d["deficit"])==(7*k,3*k,k,k)
            assert d["fixed"]==(5*k if star else 0)
    # Move a selected and an unselected occurrence between two W ternaries.
    s,t=paths(2)
    t=list(t)
    x,y=5,7+2
    assert t[x][0]!=t[y][0] and t[x][0]%3==t[y][0]%3==2
    t[x],t[y]=(t[y][0],*t[x][1:]),(t[x][0],*t[y][1:])
    rows,out,d=measured(s,t)
    assert out is None and d["slack"]==0
    assert not any(all(sum(word[x] for x in r)==1 for r in rows)
                   for word in product((0,1),repeat=len(t)))
    print("small matching tables",cases,"slack one",slack_one,"tight inconsistent",tight_no,
          "isolated/tied positive, and 16384 ternary-contradiction checks",flush=True)


def physical(k, star, seed):
    s,t=paths(k,star)
    regular,copies=regularize_five(matching_image(s,t).rows())
    rng=Random(seed)
    labels=list(range(1,len(copies)+1))
    rng.shuffle(labels)
    signs=[rng.choice((-1,1)) for _ in labels]
    rows=[tuple(labels[abs(x)-1]*signs[abs(x)-1]*(1 if x>0 else -1) for x in r) for r in regular]
    rng.shuffle(rows)
    del regular,copies
    chart,_,old,old_price=low_loss_word(rows)
    record={}
    selection=counted_selection(chart.scopes,chart.shores,record=record)
    word,cost=chart.extend(selection)
    assert cost==boolean_score(rows,word)==0
    assert record["sites"]==7*k and record["slack"]==0
    if star:
        assert old_price>=15*5*k
    else:
        assert k==2 and old_price==90
    print("received",len(rows),len(word),"protected",star,"old/new",old_price,cost,record,flush=True)
    for name,bits,expected in (("old",old,old_price),("tight",word,0)):
        for d in (False,True):
            score=complete_native(rows,bits,d)
            assert score[2]==expected
            print(name,score,flush=True)


if __name__=="__main__":
    exact_controls()
    physical(2,False,525138)
    physical(2,True,525142)
