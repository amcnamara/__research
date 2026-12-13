"""Interpolate affine tensor coefficients, sharing one unknown bit across each pair."""

from collections import Counter
from itertools import product

from interpolating_a_prescribed_tensor_at_the_forced_ranks import (
    Refusal, Unordered, by_positions, coeff, deficit, gram_screen, partial_orders,
    pin_tests, require, slots,
)
from reading_a_marked_syndrome_from_an_unordered_affine_inventory import span_cost
from interpolating_binary_tensor_rows_from_unordered_intervals import (
    intervals, small_observations,
)


def solve(r, width, observations, cap, stats):
    """Input (ordered coefficient masks, unordered affine words) in blocks of 1 or 2.

    An observation supplies all coefficients of one affine function including
    its constant. A different switch per bit would lose this correspondence.
    Return every chart up to cap, or record the residual dimension and decline.
    """
    piv = {}
    variables = width*r
    consistent = True
    for masks, values in observations:
        require(len(masks)==len(values) in (1,2), "need singleton or pair")
        require(all(0<=x<1<<r for x in masks), "coefficient range")
        require(all(0<=x<1<<width for x in values), "word range")
        delta = values[0]^values[-1]
        switch = 0
        if delta:
            switch = 1<<variables
            variables += 1
        for mask, value in zip(masks, values):
            for b in range(width):
                v = (mask<<(b*r)) | (switch if delta>>b&1 else 0)
                y = value>>b&1
                while v:
                    j = v.bit_length()-1
                    if j not in piv:
                        piv[j] = v,y
                        break
                    a,f = piv[j]
                    v ^= a
                    y ^= f
                else:
                    if y:
                        consistent = False
    free = [i for i in range(variables) if i not in piv]
    # Unequal pairs have a unique switch once the slots are known.
    require(all(i<width*r for i in free), "free switch")
    stats.update(variables=variables,rank=len(piv),consistent=consistent,free=len(free))
    if not consistent or 1<<len(free)>cap:
        return []
    out = []
    order = sorted(piv)
    for word in range(1<<len(free)):
        x = sum(1<<i for j,i in enumerate(free) if word>>j&1)
        for j in order:
            mask,y = piv[j]
            if ((x&mask).bit_count()^y)&1:
                x |= 1<<j
        out.append(tuple(sum(((x>>(b*r+i))&1)<<b for b in range(width)) for i in range(r)))
    return out


def rows_of_pairs(names,before,after,pool,k):
    first = 16
    for group in intervals(names,before,after,pool):
        last = first+len(group)
        if len(group)<=2 and all(2*pool[x][1]<k for x in group):
            yield (tuple(coeff(i//16,i//4%4,i%4) for i in range(first,last)),
                   tuple(pool[x][0] for x in group))
        first = last
    require(first==64, "missing observations")


def paired(paths,labels,pool,k,mark,stats,cap=64):
    """The 64-cell layout after the usual incidence and repeated-copy checks."""
    require(len(labels)==64 and len(pool)==48 and k>=3 and 1<=cap<=64, "layout")
    count = Counter()
    for f,h in pool.values():
        require(f>=0 and 0<=2*h<=k, "multiplicity")
        count[f] += k-h
        count[f^1] += h
    width = max(count).bit_length()
    surviving = {0,1}
    stats["orders"] = []
    for orient in partial_orders(paths,labels):
        trial = {}
        stats["orders"].append(trial)
        for name,single in (("singletons",True),("sums",False)):
            _,rank,ok = slots(small_observations(k,singletons=single)(*orient,pool),4)
            trial[name] = rank,ok
        rows = list(rows_of_pairs(*orient,pool,k))
        trial["pairs"] = sum(len(g)==2 for g,_ in rows)
        trial["deficits"] = []
        for t in solve(4,width,rows,cap,trial):
            loss = deficit(t,count,k)
            trial["deficits"].append(loss)
            if loss>2*k:
                continue
            chart = {ix:t[sum(ix)] for ix in product(range(2),repeat=3)}
            for b in tuple(surviving):
                if not gram_screen(pin_tests(chart,mark,b),3,{}):
                    surviving.remove(b)
    return next(iter(surviving)) if len(surviving)==1 else None


def read(rows,rhs,mark,stats):
    """Only the displayed shuffled matrix, syndrome and physical mark."""
    try:
        physical = Unordered(rows,rhs,mark)
        require(len(rows)%136==0,"small regular layout")
        k = len(rows)//68
        pool = physical.trace(k)
        args = physical.paths,physical.big,pool,k,physical.marker
        stats["paths"] = sorted(sum(map(len,path)) for path in physical.paths)
        # Cheap incumbent. Charge only the witnessed sites, replacing every
        # other summand in the Hamming objective by zero at the same cutoff.
        counts = Counter({0:len(rows)-k*len(pool)})
        require(counts[0]>=0, "physical budget")
        for f,h in pool.values():
            counts[f] += k-h
            counts[f^1] += h
        old = {}
        stats["projection"] = span_cost(counts,physical.marker,old),old
        for key,obs in (("fixed",None),("aggregate",small_observations(k))):
            old = {}
            stats[key] = by_positions(*args,old,observations=obs),old["trials"]
        return paired(*args,stats)
    except (ValueError, IndexError, KeyError, Refusal):
        return None
