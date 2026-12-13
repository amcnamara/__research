"""Finite controls for raw_values, unit jumps and a hidden sparse threshold."""
from itertools import combinations, product
from random import Random

from check_rigid_groups_using_only_the_maximum_gram_total import compare
from rigid_site_groups_from_changes_of_a_real_total import probe_groups
from signed_slack_groups_from_unfiltered_integer_maxima import masks, power_masks, probe, raw_values


def exact():
    ids = (0,1,2)
    words = tuple(w for w in product((0,1), repeat=3) if 1 <= sum(w) <= 2)
    # Permutation and simultaneous complement preserve this table. Sample
    # each orbit, and one further direction independently as a check.
    values = {}
    for w in ((1,2,2), (-1,2,2), (1,-2,2)):
        actual = {sum(c*b for c,b in zip(w,x)) for x in words}
        feasible = tuple(raw_values({ids:words},3,ids,w))
        print('direction, true totals, real integers', w, sorted(actual), feasible,
              flush=True)
        assert max(feasible) == max(actual) and min(feasible) == min(actual)
        for v in (w, tuple(-c for c in w)):
            values[tuple(sorted(v))] = max(actual) if v == w else -min(actual)
    for flip in product((0,1), repeat=3):
        def maximum(w):
            v = tuple(-c if b else c for b,c in zip(flip,w))
            return values[tuple(sorted(v))]+sum(c for b,c in zip(flip,w) if b)
        answer = probe(ids, maximum, {})
        compare(answer, [tuple((i,1-b) for i,b in zip(ids,flip))])
    print('three-bit signed capacities [1,2] passed all 8 orientations')


def maximum(groups, ids):
    index = {j:i for i,j in enumerate(ids)}
    def f(w):
        total = 0
        for k,g in groups:
            total += sum(w[index[j]] for j,b in g if not b)
            v = sorted((w[index[j]]*(2*b-1) for j,b in g),reverse=True)
            total += sum(v[:k])+sum(max(0,c) for c in v[k:len(v)-k])
        return total
    return f


def every():
    cases = calls = 0
    for lengths in ((3,3),(4,3),(4,4),(3,2)):
        n = sum(lengths)
        for signs in product((0,1), repeat=n):
            groups = []
            start = 0
            for size in lengths:
                groups.append((1,[(j,signs[j]) for j in range(start,start+size)]))
                start += size
            for seed in (0,1):
                order = Random(seed).sample(range(n), n)
                log = {}
                got = probe(order,maximum(groups,order),log)
                compare(got,[g for _,g in groups])
                calls += log['calls']
                cases += 1
    print('two-group controls', cases, 'maxima', calls)


def alternating():
    for d,e in ((6,1),(13,5),(13,13)):
        n = 240+d+e
        ids = tuple(range(n))
        groups = [(60,[(j,j%2) for j in pool]) for pool in (ids[:120+d],ids[120+d:])]
        f = maximum(groups,ids)
        a,b = {},{}
        assert not probe_groups(ids,f,a)
        answer = probe(ids,f,b)
        compare(answer,[g for k,g in groups])
        print('widths, rigid and slack calls', d,e,a,b)


def sparse():
    n,t = 7,4
    candidates = list(power_masks(n,t))
    for pos in combinations(range(n),t):
        assert len({tuple(v[i] for i in pos) for v in candidates}) == 1 << t
    print('unknown subsets of 7, size four, full orientations per subset', 35, 16)


def hashed():
    ids = tuple(range(16))
    subset = [0,1,3,4,5,6,7,8,9,10,12,13,14,15]
    polarities = [-1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1]
    groups = [(1,[(j,int(a>0)) for j,a in zip(subset,polarities)]),
              (1,[(2,0),(11,0)])]
    score = max(abs(sum(w[i]*a for i,a in zip(subset,polarities)))//2
                for w in masks(16,0))
    # No initial seed reaches either endpoint at any of the 14 hidden pivots.
    assert score == 10
    f = maximum(groups,ids)
    a,b = {},{}
    compare(probe(ids,f,a), [groups[1][1]])
    compare(probe(ids,f,b,1),[g for _,g in groups])
    print('hidden subset, best unbucketed, two sweeps', subset,score,a,b)
    # Width m-2 excludes exactly two antipodes. Each linear maximum can differ
    # from its box maximum for at most one of the 2^(m-1) orientation pairs.
    m = 7
    tests = unique = 0
    for w in product((-1,0,1),repeat=m):
        box = sum(max(0,c) for c in w)
        affected = 0
        for tail in product((0,1),repeat=m-1):
            g = [(1,list(enumerate((1,)+tail)))]
            affected += int(maximum(g,range(m))(w) < box)
        assert affected == int(0 not in w)
        unique += affected
        tests += 1
    print('all directions, affected pairs', tests,unique)


if __name__ == '__main__':
    hashed()
    sparse()
    every()
    alternating()
    exact()
