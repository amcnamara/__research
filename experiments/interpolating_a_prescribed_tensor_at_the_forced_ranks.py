"""One affine interpolation per oriented partial order, with no extension search."""

from collections import Counter
from itertools import product

from global_moment_test_for_a_prescribed_cubic_syndrome import gram_screen,pin_tests
from orienting_disconnected_cubic_checks_by_transitive_comparison import (
    require,Refusal,closure,implied,force)
from reading_a_marked_syndrome_from_an_unordered_affine_inventory import coeff,encoded
from reading_the_repeated_tensor_incidence_on_two_permuted_shores import Unordered


def partial_orders(paths,labels):
    """Keep even a stalled seed. Every consistent extension respects the implications."""
    names = sorted(labels)
    idx = {v:i for i,v in enumerate(names)}
    pp = []
    for p in paths:
        flat = [x for g in p for x in g]
        require(len(p)>=2 and all(p) and len(set(flat))==len(flat)
                and set(flat)<=labels,"invalid support")
        pp.append(tuple(tuple(idx[x] for x in g) for g in p))
    seen = set()
    for start in sorted(range(len(pp)),key=lambda i:-len(pp[i])):
        before = [0]*len(names)
        p = pp[start]
        force(before,p)
        todo = pp[:start]+pp[start+1:]
        while True:
            closure(before)
            new,rest = [],[]
            for q in todo:
                s = implied(before,q)
                if s:
                    new.append(q[::s])
                else:
                    rest.append(q)
            if not new:
                break
            for q in new:
                force(before,q)
            todo = rest
        # Reverse the entire closure, without committing to a particular
        # orientation for paths that still had no forced comparison.
        after = [sum(1<<j for j,v in enumerate(before) if v>>i&1)
                 for i in range(len(names))]
        for a,b in ((before,after),(after,before)):
            if tuple(a) not in seen:
                seen.add(tuple(a))
                yield names,a,b
        if not todo:
            return


def fixed_cells(names,before,after):
    return {before[i].bit_count():v for i,v in enumerate(names)
            if before[i].bit_count()+after[i].bit_count()==len(names)-1}


def slots(rows,dim):
    """Simultaneously solve each coefficient of the common affine functions."""
    piv = {}
    consistent = True
    for row,y in rows:
        while row:
            j = row.bit_length()-1
            if j not in piv:
                piv[j] = row,y
                break
            mask,z = piv[j]
            row ^= mask
            y ^= z
        else:
            consistent &= y==0
    if not consistent or len(piv)!=dim:
        return None,len(piv),consistent
    values = []
    for i in range(dim):
        mask,y = piv[i]
        for j,v in enumerate(values):
            if mask>>j&1:
                y ^= v
        values.append(y)
    return tuple(values),dim,True


def deficit(values,counts,k):
    return sum(max(0,k*d-counts[f]) for f,d in encoded(values).items())


def by_positions(paths,labels,pool,k,marker,stats,observations=None):
    """Actual input forms for the 64-cell realization of the general criterion."""
    require(len(labels)==64 and len(pool)==48 and k>=3,"wrong layout")
    counts = Counter()
    for f,minority in pool.values():
        require(0<=2*minority<=k,"multiplicity")
        counts[f] += k-minority
        counts[f^1] += minority
    remaining = {0,1}
    stats["trials"] = []
    for names,before,after in partial_orders(paths,labels):
        known = fixed_cells(names,before,after)
        if observations is None:
            rows = [(coeff(j//16,j//4%4,j%4),pool[x][0])
                    for j,x in known.items() if x in pool]
        else:
            rows = observations(names,before,after,pool)
        answer,r,ok = slots(rows,4)
        loss = None if answer is None else deficit(answer,counts,k)
        stats["trials"].append((len(known),r,ok,loss))
        if answer is None or loss>2*k:
            continue
        t = {ix:answer[sum(ix)] for ix in product(range(2),repeat=3)}
        for b in tuple(remaining):
            if not gram_screen(pin_tests(t,marker,b),3,{}):
                remaining.remove(b)
    return next(iter(remaining)) if len(remaining)==1 else None


def read(rows,rhs,p,stats):
    """Use only the two shuffled shores, actual syndrome and marked column."""
    try:
        physical = Unordered(rows,rhs,p)
        require(len(rows)%136==0,"small tensor size")
        k = len(rows)//68
        pool = physical.trace(k)
        return by_positions(physical.paths,physical.big,pool,k,physical.marker,stats)
    except (ValueError,IndexError,KeyError,Refusal):
        return None
