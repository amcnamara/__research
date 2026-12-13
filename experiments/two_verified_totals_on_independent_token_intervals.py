"""Test two integer CRT totals together on the same numbered bits.

A real rejection is always checked with the old single-direction calls.
Directions may compare both totals at once without being the only two
independently filtered calls.
"""
from itertools import chain, product

from centered_integer_from_arbitrary_projected_charge_rows import crt, raw_values
from one_decisive_count_from_independent_demand_intervals import (
    Quotient, acquire_groups, add, vector,
)
from one_weighted_integer_on_numbered_demand_clusters import certify
from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, moments, pin_tests, progressions,
)
from signed_directions_in_several_numbered_field_rows import untyped


def lift(quotients, free, fields, ids, sparse):
    """Try all centered targets, filling rigid coefficients by elimination."""
    for h in range(15):
        u = {**sparse,-1:h}
        z = {q:f.reduce(u) for q,f in quotients.items()}
        if any(i >= -1 for v in z.values() for i in v):
            continue
        for j,g in enumerate(free):
            add(u,g,crt(z[3].get(-2-j,0),z[5].get(-2-j,0)))
        weights = tuple(u.get(i,0) for i in ids)
        rhs = certify(fields,ids,weights)
        if rhs is not None:
            assert all((2*rhs[q]-sum(map(abs,weights))-h)%q==0 for q in (3,5))
            yield weights,rhs


def family(fields, ids, groups):
    """The small pattern used by the growing example, without rigid names."""
    free = [vector(g) for g,d in groups if d==0]
    quotients = {q:Quotient(q,fields[q],free) for q in (3,5)}
    for a,b,c in product(*(tuple(j for j,(_,d) in enumerate(groups) if d==u)
                           for u in (7,8,8))):
        if b==c:
            continue
        x,y,z = (vector(groups[j][0]) for j in (a,b,c))
        for t,v in product((-1,1),repeat=2):
            p = add(dict(x),y,t)
            r = add(add(dict(x),y,-t),z,v)
            yield from product(lift(quotients,free,fields,ids,p),
                               lift(quotients,free,fields,ids,r))


def filtered(answer, values):
    w,r = answer
    neg = sum(max(0,-a) for a in w)
    return tuple(x for x in values(w) if all((x+neg)%q==v for q,v in r.items()))


def survivors(first, second, values):
    candidates = list(product(filtered(first,values),filtered(second,values)))
    stages = [tuple(candidates)]
    for b in (-1,1):
        w = tuple(i+b*j for i,j in zip(first[0],second[0],strict=True))
        live = set(values(w))
        stages.append(tuple((x,y) for x,y in candidates if x+b*y in live))
    both = tuple(sorted(set(stages[1]) & set(stages[2])))
    return tuple(stages)+(both,)


def trial(tables,length,log,exponent):
    if tables is None:
        return False
    try:
        field = {q:moments(tables,q) for q in (3,5)}
        for ids in chain(untyped(tables),progressions(length)):
            def values(w):
                return raw_values(tables,length,ids,w)
            def maximum(w):
                return max(values(w),default=0)
            info = {}
            found = acquire_groups(ids,maximum,info,exponent)
            if not found:
                continue
            fields = {q:p.on(ids) for q,p in field.items()}
            for u,v in family(fields,ids,found):
                if not survivors(u,v,values)[-1]:
                    log.update(sites=ids,**info)
                    return False
    except EmptyTable:
        return False
    return True


def read(m,s,p,t,log,*,exponent=0):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout,(tensor,marker) in layouts(m,s,p,t):
        traces = log[layout] = {0:{},1:{}}
        length = max(max(key) for key in tensor)+1
        live = [b for b in range(2)
                if trial(pin_tests(tensor,marker,b),length,traces[b],exponent)]
        if len(live) == 1:
            return live[0]
    return None
