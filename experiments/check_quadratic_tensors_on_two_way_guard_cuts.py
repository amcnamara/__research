"""Direct tests of the known-filter variant and the affine inverse."""
from itertools import combinations
from random import Random
from types import SimpleNamespace

from guard_witness_lists_on_a_tree_of_permission_cuts import (
    accepts, evaluate, tree_filters, tree_representatives, units)
from check_guard_trees_by_exact_local_words import scene, tree
from inserting_unary_guards_between_ordered_polar_planes import unpack
from keeping_an_extra_test_live_on_mixed_quadratic_rows import multiply
from testing_affine_identities_when_the_mixed_polar_has_rank_two import mix


def arbitrary(h):
    rows,tests=scene(h)
    n=len(rows)
    rng=Random(71)
    G=mix(n,rng)

    def word(x):
        return sum(((((g>>1)&x).bit_count()^g)&1)<<i for i,g in enumerate(G))

    def fail(m,b):
        r=b^1
        for i,g in enumerate(G):
            if (m>>i)&1:
                r^=g
        return unpack(r)

    F=[multiply(unpack(g),fail(*a)) for g,a in zip(G,rows)]
    F.extend(fail(*p) for p in tests)
    W=SimpleNamespace(chart=SimpleNamespace(flags=G),flags=rows,tests=tests)
    X={x for x in range(1<<n) if accepts(rows,tests,word(x))}
    assert X=={x for x in range(1<<n) if not any(evaluate(f,x) for f in F)}
    shape=tree(h)
    assert set(tree_representatives(n,F,W,shape))<=X
    assert tree_filters(n,F,W,[],shape,1)==('outside',None)
    assert tree_filters(n,F,W,[{0}]*4,shape)==('outside',None)
    U=units(n)
    slots=[0]+U+[a|b for a,b in combinations(U,2)]
    results=[]
    for count in range(4):
        wins=0
        for i in range(20):
            Q=[{m for m in slots if rng.randrange(2)} for _ in range(count)]
            if i==0 and count:
                Q[-1]={0}
            if i==1 and count>=2:
                Q[-1]=Q[0]^{0}
            Y={x for x in X if not any(evaluate(q,x) for q in Q)}
            answer=tree_filters(n,F,W,Q,shape)
            if Y:
                assert answer[0]=='verified' and answer[1] in Y
                wins+=1
            else:
                assert answer==('empty',None)
        results.append(wins)
    print(n,len(X),results,flush=True)


if __name__=='__main__':
    for h in (3,4,5,6):
        arbitrary(h)
