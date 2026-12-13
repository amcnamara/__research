"""Recover a short list of source orders from unordered chains of XORs."""
from collections import defaultdict
from itertools import combinations, permutations
from math import prod, factorial


class Refusal(ValueError):
    pass


def require(ok,msg):
    if not ok:
        raise Refusal(msg)


def compared(path):
    """Consecutive links of an order, including both tied pairs at its ends."""
    for left,right in zip(path,path[1:]):
        for i in left:
            for j in right:
                yield i,j


def infer(paths,labels):
    """Each path lists consecutive antichains. The orientation is unknown.
    Orient paths through strict comparisons, take transitive closure and
    price every remaining tie. A refusal is only a missing order certificate.
    """
    places = [{x:j for j,row in enumerate(a) for x in row} for a in paths]
    for a,t in zip(paths,places):
        require(len(a)>=2 and sum(map(len,a))==len(t) and t.keys()<=labels,"path")
    directions = {}
    if places:
        directions[0]=1
    todo = list(directions)
    while todo:
        i = todo.pop()
        a = places[i]
        for j,b in enumerate(places):
            if j in directions:
                continue
            common = sorted(a.keys()&b.keys())
            for x,y in combinations(common,2):
                p = (a[x]-a[y])*(b[x]-b[y])
                if p:
                    directions[j] = directions[i] * (1 if p>0 else -1)
                    todo.append(j)
                    break
    require(len(directions)==len(places),"disconnected path orientations")
    before = {v:set() for v in labels}
    for j,path in enumerate(paths):
        for x,y in compared(path[::directions[j]]):
            before[y].add(x)
    for x in labels:
        for y in labels:
            if x in before[y]:
                before[y].update(before[x])
    groups = defaultdict(list)
    for v,a in before.items():
        require(v not in a,"cyclic path order")
        groups[len(a)].append(v)
    bins = [groups[i] for i in sorted(groups)]
    require(prod(factorial(len(g)) for g in bins)<=4,"uncertified internal ties")
    for x,y in zip(bins,bins[1:]):
        require(all(set(x)<=before[i] for i in y),"incomparable chains")
    orders = [()]
    for group in bins:
        orders = [x+y for x in orders for y in permutations(group)]
    return orders+[a[::-1] for a in orders]


def path(seq):
    return [tuple(seq[:2]),*((q,) for q in seq[2:-2]),tuple(seq[-2:])]


if __name__=="__main__":
    from random import Random
    for n in (64,128,256):
        rng = Random(60871+n)
        a = list(range(n))
        rng.shuffle(a)
        chains = [path([u for u in a if rng.getrandbits(1)])[::rng.choice((-1,1))] for _ in range(n)]
        orders = infer(chains,set(a))
        assert len(orders)==8 and tuple(a) in orders
        assert all(o[:2]==tuple(a[:2]) or set(o[:2]) in (set(a[:2]),set(a[-2:])) for o in orders)
        print("names, paths, largest, orders",n,len(chains),max(sum(map(len,q)) for q in chains),len(orders))
    try:
        infer([path(range(12)),path(range(10,20))],set(range(20)))
    except Refusal as e:
        print("expected refusal on a tied overlap",e)
    else:
        raise AssertionError("no orientation shared")
