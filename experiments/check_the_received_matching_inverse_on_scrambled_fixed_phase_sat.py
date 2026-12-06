"""Recover the complete matched images and a connected family with independent cover choices."""

from collections import Counter
from random import Random

from check_the_positive_loss_gap_on_five_use_rainbow_sat import SHORES, YES, NO
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import element_scopes, matching_image
from inverting_the_fifteen_copy_fixed_phase_matching_print import (
    fixed_block, local_map, low_loss_word, template_colors,
)
from rounding_fixed_majority_phase_sat_by_signed_pair_correlations import fixed_phase_pass
from three_state_phases_from_unordered_signed_sat_prism_clauses import ordered_phases, three_state_word


def connected_modules(k):
    """A binary four-triple cycle per cell; unary-selected helpers rule out the cyclic connectors."""
    shore = tuple(range(3*k))
    triples = []
    honest = {}
    for i in range(k):
        a = 3*i
        triples.extend(((a,a,a),(a+1,a+1,a+1),(a,a+1,a),(a+1,a,a+1),
                        (a+2,a+2,a+2),(a,3*((i+1)%k),a+2)))
        honest.update((6*i+j,int(j in (0,1,4))) for j in range(6))
    return (shore,)*3,tuple(triples),honest


def scrambled_case(shores, triples, reference, expected, seed, *, ordered_control=False):
    source = element_scopes(shores,triples)
    image = matching_image(shores,triples)
    regular, copies = regularize_five(image.rows())
    n = len(copies)
    rng = Random(seed)
    labels = list(range(1,n+1))
    rng.shuffle(labels)
    flips = [0]+[rng.randrange(2) for _ in labels]
    def hide(x):
        return labels[abs(x)-1] * (-1 if (x<0)^flips[abs(x)] else 1)
    hidden = []
    for row in regular:
        r = list(map(hide,row))
        rng.shuffle(r)
        hidden.append(tuple(r))
    rng.shuffle(hidden)
    # This call gets only the received signed integers.
    chart, selected, word, price = low_loss_word(hidden)
    assert price==expected==boolean_score(hidden,word)
    detail = {}
    incumbent = fixed_phase_pass(hidden,record=detail)
    assert detail["entry"]=="constant"
    c=Counter(map(len,source))
    expected_majority = 15*(c[1]+6*c[2]+36*c[3])
    assert boolean_score(hidden,incumbent)==expected_majority
    # Compare each recovered chart with the original only after the construction.
    received_pieces = {mapping:(element,level) for element,level,mapping in chart.pieces}
    quotient, original_names = {}, {}
    for e, (row,mapping) in enumerate(zip(source,image.names,strict=True)):
        for level in range(3):
            for index in range(5):
                named = tuple(labels[copies[v,level,index]-1] for v in mapping)
                block, _ = received_pieces[named]
                assert quotient.setdefault(e,block)==block
        for j,v in enumerate(row):
            assert original_names.setdefault(v,chart.scopes[block][j])==chart.scopes[block][j]
    assert len(set(quotient.values()))==len(source)==len(chart.scopes)
    assert len(set(original_names.values()))==len(triples)==len(selected)
    offset = chart.shores[quotient[0]]
    start = 0
    for color,shore in enumerate(shores):
        assert all(chart.shores[quotient[j]]==(offset+color)%3 for j in range(start,start+len(shore)))
        start += len(shore)
    print("received",len(hidden),"selected source loss",
          sum(sum(selected[x] for x in r)!=1 for r in chart.scopes.values()),
          "blocks",len(chart.pieces),"shore rotation",offset,flush=True)
    for tag,bits in (("inverse",word),("fixed Gram/majority",incumbent)):
        scores = tuple(complete_native(hidden,bits,d) for d in (False,True))
        assert [x[2] for x in scores]==[expected if tag=="inverse" else expected_majority]*2
        print(tag,scores,flush=True)
    if ordered_control:
        phases=image.phases(reference)
        colors={labels[p-1]:(phases[v]-s)%3 for (v,s,_),p in copies.items()}
        def slot(x):
            return -(colors[abs(x)]-((x<0)^chart.gauge[abs(x)]))%3
        aligned=[tuple(sorted(r,key=slot)) for r in hidden]
        record={}
        prior=three_state_word(aligned,record=record)
        assert record["method"]=="ordered" and boolean_score(hidden,prior)==0
        for d in (False,True):
            score=complete_native(hidden,prior,d)
            assert score[2]==0
            print("ordered phase prior",score,flush=True)
        normalized=tuple(tuple((abs(x),int(x<0)^chart.gauge[abs(x)]) for x in r) for r in hidden)
        assert ordered_phases(normalized)[0] is None


def independent_shore_rotations():
    shores=(tuple(range(6)),)*3
    left=YES+tuple(tuple(x+3 for x in t) for t in NO)
    right=left[:6]+tuple((z,x,y) for x,y,z in left[6:])
    a,b=(matching_image(shores,t) for t in (left,right))
    rename={}
    for e,mapping in enumerate(a.names):
        side,v=divmod(e,6)
        new=e if v<3 else 6*((side+1)%3)+v
        assert a.source[e]==b.source[new]
        for u,w in zip(mapping,b.names[new],strict=True):
            assert rename.setdefault(u,w)==w
    assert len(rename)==len(set(rename.values()))
    rows={frozenset(rename[abs(x)]*(1 if x>0 else -1) for x in r) for r in a.rows()}
    assert rows==set(map(frozenset,b.rows()))
    # Copying this bijection at each level and column preserves every padding offset.
    print("independent rotation",len(rows),"signed work rows",len(rename),"sites",flush=True)


def greedy_star():
    star=((0,0,0),(0,1,2),(2,0,1),(1,2,0))
    scopes=element_scopes((tuple(range(3)),)*3,star)
    weights=[1 if len(r)==1 else 2 for r in scopes]
    weight=[sum(w for r,w in zip(scopes,weights) if v in r) for v in range(4)]
    assert weight==[6,4,4,4] and all(0 in r or len(r)==1 for r in scopes)
    d=120*6+710*3
    assert d==475*6

def run():
    independent_shore_rotations()
    greedy_star()
    for d,size,rounds in ((1,167,13),(2,921,19),(3,5823,23)):
        b=fixed_block(d)
        maps,colors=template_colors(d)
        assert len(maps)==rounds and len(maps[-1])==size==len(b.phases)+len(b.rows)
        assert len(set(colors))==len(colors) and local_map(d,b.rows)==tuple(range(1,len(b.phases)+1))
    print("all signed template labels and clauses distinguished",167+921+5823,flush=True)
    scrambled_case(SHORES,YES,None,0,525119)
    scrambled_case(SHORES,NO,None,45,525120)
    for k in (1,2):
        shores,triples,honest=connected_modules(k)
        scrambled_case(shores,triples,honest,0,525299+k,ordered_control=(k==1))


if __name__=="__main__":
    run()
