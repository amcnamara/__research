"""Exhaustive order-constrained partitions using ranks of Boolean evaluations."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random

from recovering_a_low_loss_partition_of_parity_products import limit, partition


def corners(gate):
    i,b,u,v,e = gate
    return [(i|u|v,b*i + a*u + (e^a^1)*v) for a in (0,1)]


def labels(gate):
    i,_,u,v,_ = gate
    return {i|u,i|v}


def truth(n,gate):
    tested = corners(gate)
    return sum(1<<x for x in range(1<<n) if any((x&m)==v for m,v in tested))


def rank(columns):
    # Count the full space of XORs of truth tables.
    vals = {0}
    for x in columns:
        vals |= {y^x for y in vals}
    return len(vals).bit_length()-1


def costs(gates, values, d):
    order = sorted(range(len(values)))
    groups = []
    @lru_cache(None)
    def price(items):
        return rank(values[i] for i in items)

    @lru_cache(None)
    def size(items):
        return len(set().union(*(labels(gates[i]) for i in items)))

    total = Counter()
    def extend(i):
        if i == len(order):
            total[sum(price(c) for c in groups) - price(tuple(order))] += 1
            return
        for j,c in enumerate(groups):
            trial = c+(i,)
            if size(trial) <= d:
                groups[j] = trial
                extend(i+1)
                groups[j] = c
        groups.append((i,))
        extend(i+1)
        groups.pop()
    extend(0)
    return total


def exercise(gates,n,d):
    vals = [truth(n,g) for g in gates]
    hist = costs(gates,vals,d)
    t = min(hist)
    full = rank(vals)
    rng = Random(1785)
    found = Counter()
    orders = [list(range(len(gates)))]
    for _ in range(49):
        perm = orders[0].copy()
        rng.shuffle(perm)
        orders.append(perm)
    bases = [S for S in combinations(orders[0],full) if rank(vals[i] for i in S)==full]
    for S in bases:
        orders.append(list(S)+[i for i in orders[0] if i not in S])
    for order in orders:
        columns = [vals[i] for i in order]
        plan = partition(columns,2*d+1,t)
        assert plan.rank == full
        assert sorted(i for group in plan.parts for i in group)==list(range(len(gates)))
        loss = sum(rank(columns[i] for i in group) for group in plan.parts)-full
        width = max(len(set().union(*(labels(gates[order[i]]) for i in group)))
                    for group in plan.parts)
        assert loss == plan.loss <= t and width <= limit(d,t)
        found[(plan.long,plan.long_rank,len(plan.packs),width,loss)] += 1
    print("sites",n,"edges",len(gates),"bases",len(bases),"hist",sorted(hist.items()),"plans",sorted(found.items()))
    return found


def ring(extra):
    path = [(j,j+1) for j in range(8)] + [(0,9)]
    if extra:
        path += [(0,10),(1,10)]
    return [(1,1,2<<i,2<<j,0) for i,j in path+[(8,0),(8,9)]]


if __name__ == "__main__":
    for extra in (False,True):
        exercise(ring(extra),11+int(extra),3)
