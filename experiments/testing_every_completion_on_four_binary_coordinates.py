"""Exact small substitute for the even-cycle decision and CPM interfaces."""
from collections import Counter
from functools import lru_cache,reduce
from itertools import combinations,combinations_with_replacement
from operator import xor

from comparing_every_small_graphic_choice_after_periods import direct,normalize
from recovering_a_hidden_parity_above_graphic_menu_differences import (
    acquire_line,complete,parity_problem,project,realize,solver)


def projects(D,p):
    # The quotient by p in ambient dimension four has rank at most three.
    return len({project(x,p) for x in D}-{0})<=6


@lru_cache(None)
def even(D):
    return any(projects(D,p) for p in range(1,16))


def oracle(D):
    return even(tuple(D))


def small():
    counts=Counter()
    finals=set()
    for m in range(1,1<<15):
        D=[i+1 for i in range(15) if m>>i&1]
        full=complete(D,oracle)
        if full is None:
            assert not any(projects(D,p) for p in range(1,16))
            counts["outside"]+=1
            continue
        assert set(D)<=set(full)
        assert all(z in full or not oracle(sorted([z]+full))
                   for z in {x^y for x,y in combinations(full,2)})
        valid=[p for p in full if projects(full,p)]
        assert valid and all(projects(D,p) for p in valid)
        if not any(p in D for p in valid):
            counts["new anchors only"]+=1
        counts[len(full)]+=1
        finals.add(tuple(full))
    for D in sorted(finals):
        assert acquire_line(D,oracle,quick=False)
    print("all nonempty subsets",counts,len(finals))


def all_buckets():
    # Three bits, top bit carried as the extra condition. Do not quotient periods.
    reps=sorted({normalize(T) for k in range(1,9)
                 for T in combinations(range(8),k)})
    graph=realize([1,2,3],True)
    counts=Counter()
    for X in combinations_with_replacement(reps,2):
        actual=direct(X)
        pre=solver(sorted(set().union(*X)))[0]
        for y in range(8):
            if pre(y) is None:
                continue
            status,out,log=parity_problem(X,y,4,graph)
            assert status==("verified" if y in actual else "empty")
            if out is not None:
                assert reduce(xor,out)==y and all(a in T for T,a in zip(X,out))
            if isinstance(log[0],dict):
                counts[tuple(sorted(log[0]))]+=1
            else:
                counts["duplicate"]+=1
    print("zero, parallel, triangle, star",counts)


if __name__=="__main__":
    all_buckets()
    small()
