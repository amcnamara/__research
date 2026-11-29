"""Verify the literal routing paths, signed scores and public near-word on the expanding hard image."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_seven_linear_filters_after_three_copy_erasures import noisy_dictator
from decoding_erased_three_and_five_label_sat_answers import omitted_rows
from expanding_the_clause_walk_by_rewiring_unused_helpers import (
    rewire_numbered_print, row_permutations, split_five_occurrences,
)
from public_two_copy_lists_for_gap_sat import (
    from_sat, lift_sat, near_word_from_regular_print, public_types_from_regular_print, recover_sat,
)


def permutations():
    tests=0
    for n in tuple(range(8,530))+(2311,2312,2449,2450,6601,7350,16003,49000):
        tau,pi=row_permutations(n)
        assert sorted(tau)==sorted(pi)==list(range(n)) and all(pi[pi[r]]==r for r in range(n))
        sizes=[]
        seen=set()
        for r in range(n):
            if r in seen:
                continue
            k=r
            group=[]
            while k not in seen:
                seen.add(k)
                group.append(k)
                k=tau[k]
            assert k==r and group==list(range(r,r+len(group)))
            sizes.append(len(group))
        assert min(sizes)>=8 and max(sizes)<=32 and len(sizes)==isqrt(n//8)**2
        if n>=2312:
            assert max(sizes)<=9
        tests+=n
    return tests


def routing_paths(rows, count):
    tau,pi=row_permutations(count)
    internal=Counter()
    outside=Counter()
    def path(vertices,congestion):
        for u,v in zip(vertices,vertices[1:]):
            assert u!=v and set(map(abs,rows[u]))&set(map(abs,rows[v]))
            congestion[tuple(sorted((u,v)))]+=1
    def guard(r,i,sign=0):
        return count+2*(3*r+i)+sign
    def fill(r,i=0):
        return 7*count+3*r+i
    for r in range(count):
        for i,s in product(range(3),range(2)):
            path([r,guard(r,i,s)],internal)
        for s in range(3):
            path([r,guard(r,0),fill(r,s)],internal)
        for t,i in ((tau[r],1),(pi[r],2)):
            path([r,guard(r,0),fill(r),guard(t,i),t],outside)
    assert max(internal.values())==4 and max(outside.values())==2
    return sum(internal.values()),sum(outside.values())


def formulas():
    bad = contradictory_source()
    good = bad.copy()
    good[12] = tuple(map(abs,bad[12]))
    return bad,good


def direct_cost():
    rng=Random(4232)
    checks=0
    for clauses in formulas():
        rows,groups=split_five_occurrences(clauses)
        assert set(Counter(abs(v) for row in rows for v in row).values())=={5}
        assert all(len(set(map(abs,row)))==3 for row in rows)
        for word in product(range(2),repeat=9):
            w=dict(enumerate(word,1))
            x=dict.fromkeys(range(1,6*len(clauses)+1),0)
            for v,group in groups.items():
                for z in group:
                    x[z]=w[v]
            assert len(omitted_rows(rows,x))==len(omitted_rows(clauses,w))
            for _ in range(rng.randrange(1,12)):
                x[rng.choice(tuple(x))]^=1
            rounded={v:int(sum(x[z] for z in group)>=3) for v,group in groups.items()}
            assert len(omitted_rows(clauses,rounded))<=2*len(omitted_rows(rows,x))
            checks+=1
    return checks,routing_paths(rows,15)


def exact_kernel():
    results=[]
    for clauses in formulas():
        encoded=from_sat(clauses)
        rows=rewire_numbered_print(encoded.rows,to_expander=True)
        restored=rewire_numbered_print(rows,to_expander=False)
        assert restored==encoded.rows
        assert all(len(set(map(abs,row)))==3 for row in rows)
        assert set(Counter(abs(v) for row in rows for v in row).values())=={5}
        assert public_types_from_regular_print(restored)==encoded.types
        w={i:int(i<=3) for i in range(1,10)}
        x=lift_sat(encoded,clauses,w)
        assert recover_sat(encoded,clauses,x)==w
        assert len(omitted_rows(rows,x))==len(omitted_rows(clauses,w))
        near=near_word_from_regular_print(restored)
        losses=omitted_rows(rows,near)
        assert len(losses)<=len(clauses)//8
        # At this registered print the common-scope characters of the public near-word are legal.
        scopes=Counter(tuple(sorted(map(abs,row))) for row in rows)
        assert all(scopes[tuple(sorted(map(abs,rows[r])))]==1 for r in losses)
        a,b=routing_paths(rows,len(rows)//10)
        native=noisy_dictator(rows,x) if not omitted_rows(clauses,w) else None
        results.append((len(rows),len(losses),a,b,native))
    # An endpoint change cannot be accepted by the received-expander parser.
    altered=list(rows)
    altered[-1]=tuple(-v for v in altered[-1])
    try:
        rewire_numbered_print(altered,to_expander=False)
    except ValueError:
        pass
    else:
        raise AssertionError("a damaged supplied filler survived verification")
    return results


def margins():
    for k in (9,32):
        c=F(k*k,36)*(1+F(10*k,3))
        assert c<=(70 if k==9 else 3100)
    assert 15*(16+20*70*8)<170000
    assert 15*(16+20*3100*8)<7500000
    return 170000,7500000


if __name__=="__main__":
    print("Labelled torus ports and reversal tests",permutations())
    print("Coherent direct scores, perturbed rounded costs and path uses",direct_cost())
    print("Gap denominators for large and arbitrary split prints",margins())
    print("Exact hard endpoints, near-word loss, all routing paths and native scores",exact_kernel())
