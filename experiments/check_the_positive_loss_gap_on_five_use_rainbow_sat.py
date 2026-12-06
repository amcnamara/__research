"""Replay every arity, arbitrary-private forcing, the density denominator and full SAT words."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_exactly_five_uses_on_the_signed_rainbow_sat_promise import actual_sat
from check_the_fixed_observed_gauge_on_five_use_sat import unit_closure
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import (
    block_word, element_scopes, matching_image, regular_cost_per_copy, regular_word,
)
from five_use_sat_with_the_received_majority_rainbow_gauge import COLORS, fixed_block, shifted


SHORES = (tuple(COLORS),)*3
YES = ((0,0,0),(0,0,1),(0,1,0),(1,0,2),(1,2,0),(2,1,2))
NO  = ((0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,2,2),(2,1,2))


def check_arity_blocks():
    expected = ((78,89,1), (438,483,6), (2790,3033,36))
    for arity, (sites,rows,unanimous_negative) in enumerate(expected,1):
        block = fixed_block(arity)
        signed = Counter(lit for row in block.rows for lit in row)
        assert len(block.phases)==sites and len(set(map(frozenset,block.rows)))==len(block.rows)==rows
        assert all(signed[v]+signed[-v]<=5 and signed[-v]<=2 for v in range(1,sites+1))
        assert sum(all(x<0 for x in row) for row in block.rows)==unanimous_negative
        assert all(len({(block.phases[abs(lit)-1][k] - (lit<0))%3 for lit in row})==3
                   for k in range(arity) for row in block.rows)
        forced = 0
        for u, outputs in block.tasks.items():
            known = unit_closure(block.rows, (block.root_names[u], -block.root_names[shifted(u,1)]))
            assert all(known[abs(x)]==(x>0) for x in outputs)
            forced += len(outputs)
        verts = tuple(block.root_names)
        diagonal = [tuple(shifted(u,c) for c in COLORS) for u in verts
                    if u == min(shifted(u,c) for c in COLORS)]
        triangles = {frozenset((x,y,tuple(3-a-b for a,b in zip(x,y)))) for x,y in combinations(verts,2)
                     if all(a!=b for a,b in zip(x,y))}
        transversals = {frozenset(w) for w in product(*diagonal)
                        if all(set(w).intersection(t) for t in triangles)}
        assert transversals == {frozenset(v for v in verts if v[k]==c)
                                 for k in range(arity) for c in COLORS}
        for roles in product((0,1),repeat=arity):
            across = []
            for level in COLORS:
                bits, disabled = block_word(roles,level)
                word = dict(enumerate(bits,1))
                assert boolean_score(block.rows,word)==len(disabled)
                assert len(disabled)==(1 if arity==1 else 2)*abs(sum(roles)-1)
                across.append(bits)
            assert all(any(column) for column in zip(*across,strict=True))
        print("arity",arity,"sites/rows",sites,rows,"forced outputs",forced,
              "root choices",3**len(diagonal),"slices",len(transversals),flush=True)


def check_images():
    for honest, triples in ((True,YES),(False,NO)):
        image = matching_image(SHORES,triples)
        scopes = element_scopes(SHORES,triples)
        assert len(set(scopes))==9 and image.source==scopes
        assert [Counter(map(len,scopes[j:j+3])) for j in (0,3,6)]==[{1:1,2:1,3:1}]*3
        choices = tuple(product((0,1),repeat=len(triples)))
        def missed(b):
            return sum(sum(b[v] for v in r)!=1 for r in scopes)
        def charge(b):
            return sum((1 if len(r)==1 else 2)*abs(sum(b[v] for v in r)-1) for r in scopes)
        h = min(map(missed,choices))
        assert h==(0 if honest else 2)
        b = min(choices,key=lambda b:(charge(b),b))
        assert missed(b)==h and charge(b)==(0 if honest else 3)
        reduced=tuple(image.rows())
        sat=actual_sat(reduced)
        assert honest==(sat is not None)
        if sat is not None:
            assert missed(image.decode(sat))==0
        regular, copies = regularize_five(reduced)
        assert len(regular)==15*regular_cost_per_copy(scopes)==245250
        assert len(copies)==147150 and len({frozenset(r) for r in regular})==len(regular)
        if honest:
            phases=image.phases(b)
            angles={p:(phases[v]-s)%3 for (v,s,_),p in copies.items()}
            assert all(len({(angles[abs(x)]-(x<0))%3 for x in r})==3 for r in regular)
        word,price = regular_word(image,copies,b)
        assert price==15*charge(b)==boolean_score(regular,word)
        # Switch signs, permute every name and row, and recover the comparison baseline.
        rng=Random(615253)
        permutation=list(range(1,len(copies)+1))
        rng.shuffle(permutation)
        flips=[0]+[rng.randrange(2) for _ in copies]
        def renamed(x):
            return permutation[abs(x)-1]*(-1 if (x<0)^flips[abs(x)] else 1)
        received = [tuple(map(renamed,reversed(r))) for r in regular]
        rng.shuffle(received)
        hidden={permutation[v-1]:b^flips[v] for v,b in word.items()}
        signs=Counter(lit for r in received for lit in r)
        assert all(signs[v]+signs[-v]==5 for v in hidden)
        majority={v:int(signs[v]>signs[-v]) for v in hidden}
        assert all(majority[permutation[v-1]]==1-flips[v] for v in word)
        assert boolean_score(received,majority)==15*3*(1+6+36)==1935
        for label, candidate, expected in (("extension",hidden,price),("received majority",majority,1935)):
            assert boolean_score(received,candidate)==expected
            scores=tuple(complete_native(received,candidate,d) for d in (False,True))
            assert [(x[1],x[2]) for x in scores]==[(4659750,expected),(6131250,expected)]
            print("honest",honest,label,"selected",b,"element loss",h,"native",scores,flush=True)
    isolated=matching_image(((0,1),)*3,((0,0,0),))
    assert len(isolated.source)==6 and all(len(row)==2 for row in isolated.source)
    h=min(sum(sum(b[v] for v in r)!=1 for r in isolated.source)
          for b in product((0,1),repeat=4))
    assert h==2 and regular_cost_per_copy(isolated.source)==4260
    assert actual_sat(tuple(isolated.rows())) is None
    print("isolated replacement",h,"per-copy clauses",4260,flush=True)


if __name__=="__main__":
    check_arity_blocks()
    check_images()
