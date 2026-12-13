"""Exhaustive criterion for two simultaneous integer windows.

Assume the independent signed groups have already been acquired. The
guaranteed limits are absolute and unsuitable for large runs. Keep the
much cheaper 7,8,8 proposals first. Smaller limits are for tests only.
"""
from itertools import combinations, product
from math import gcd

from centered_integer_from_arbitrary_projected_charge_rows import raw_values
from one_decisive_count_from_independent_demand_intervals import Quotient, one, vector
from two_verified_totals_on_independent_token_intervals import family, filtered, lift


def atoms(groups,whole):
    """A common nonzero dummy pays for all d positions."""
    for group,d in groups:
        if d:
            yield d,{j:1-2*b for j,b in group}
        if whole:
            continue
        for j,b in group:
            yield 1,{j:2*b-1}


def deviations(groups, support, scale, *, first=False, whole=False):
    rows = tuple(atoms(groups,whole))
    for length in range(min(len(rows),support)+1):
        for use in combinations(rows,length):
            if sum(d for d,_ in use)>support:
                continue
            for z in product(range(1,2*scale+1),repeat=length):
                coeff = [(x+1)//2*(1 if x%2 else -1) for x in z]
                if first and sum(abs(c)*d for c,(d,_) in zip(coeff,use))>32:
                    continue
                out = {}
                for a,(_,g) in zip(coeff,use):
                    for j,v in g.items():
                        out[j] = out.get(j,0)+a*v
                # A median-subtracted row has some zero or straddles zero.
                # The smaller bound on the spread also controls dummy removal.
                for group,d in groups:
                    vals = [out.get(j,0)*(2*b-1) for j,b in group]+[0]*d
                    if max(vals)-min(vals)>scale:
                        break
                else:
                    yield out


def normals(groups,ids,u,v):
    """A projected exchange edge or a segment endpoint suffices."""
    xy = dict(zip(ids,zip(u,v,strict=True),strict=True))
    result = {(1,0),(0,1)}
    for g,d in groups:
        points = {(xy[i][0]*(2*b-1),xy[i][1]*(2*b-1)) for i,b in g}
        if d:
            points.add((0,0))
        for x,y in combinations(sorted(points),2):
            a,b = x[1]-y[1],y[0]-x[0]
            k = gcd(a,b)*(1 if (a,b)>(0,0) else -1)
            result.add((a//k,b//k))
    return result


def hits(groups,ids,x,y,options):
    points = set(product(filtered(x,options),filtered(y,options)))
    u,v = x[0],y[0]
    for a,b in sorted(normals(groups,ids,u,v)-{(1,0),(0,1)}):
        if not points:
            break
        values = set(options(tuple(a*i+b*j for i,j in zip(u,v,strict=True))))
        points = {(s,t) for s,t in points if a*s+b*t in values}
    return points


def exhaustive(fields, ids, groups, *, limits=((32,32),(78,143)), whole=False):
    free = [vector(g) for g,d in groups if d==0]
    q = {p:Quotient(p,fields[p],free) for p in (3,5)}
    def candidates(which):
        for row in deviations(groups,*limits[which],first=which==0,whole=whole):
            if any(i>=0 for i in q[3].reduce(row)):
                continue
            yield from lift(q, free, fields, ids, row)
    for x in candidates(0):
        for y in candidates(1):
            yield x,y


def decisive(tables,length,fields,ids,groups,*,options=raw_values,limits=None,whole=False):
    """Input is one tuple with verified field projections and proposed groups.
    All rejections require passing membership and actual real screen failures.
    """
    padded = max(length,220*len(ids))
    def values(w):
        return options(tables,padded,ids,w)
    first = one(fields,ids,groups,arbitrary=not whole)
    if first and not filtered(first,values):
        return first,first
    for x,y in family(fields,ids,groups):
        if not hits(groups,ids,x,y,values):
            return x,y
    kw = {} if limits is None else {"limits":limits}
    for x,y in exhaustive(fields,ids,groups,whole=whole,**kw):
        if not hits(groups,ids,x,y,values):
            return x,y
    return None
