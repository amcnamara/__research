"""Find one excluding integer total after either field leaves arbitrary rank.

The independent interval hypothesis is used for completeness only. The
public path always recomputes the two residues and the actual real test.
"""
from collections import defaultdict
from itertools import chain

from centered_integer_from_arbitrary_projected_charge_rows import crt, raw_values
from one_weighted_integer_on_numbered_demand_clusters import certify, screen
from shared_integer_from_numbered_cubic_tables import (
    EmptyTable, moments, pin_tests, progressions,
)
from signed_directions_in_several_numbered_field_rows import untyped
from signed_slack_groups_from_unfiltered_integer_maxima import probe


def add(x, y, a=1, q=0):
    for i,v in y.items():
        t = x.get(i,0) + a*v
        if q:
            t %= q
        if t:
            x[i] = t
        else:
            x.pop(i,None)
    return x


class Quotient:
    """Coordinate -1 stores the centered right side. Smaller indices log lifts."""
    def __init__(self, q, rows, free):
        self.q = q
        self.basis = {}
        for row in rows:
            w = {i[0]:a for i,a in row.items() if i}
            w[-1] = -2*row.get((),0)-sum(w.values())
            self.insert(w)
        for j,w in enumerate(free):
            self.insert({**w,-j-2:1})

    def reduce(self, w):
        z = add({},w,1,self.q)
        for i in sorted(self.basis,reverse=True):
            if i in z:
                add(z,self.basis[i],-z[i],self.q)
        return z

    def insert(self, w):
        z = self.reduce(w)
        pivot = max(z, default=-2)
        if pivot >= -1:
            self.basis[pivot] = add({},z,pow(z[pivot],-1,self.q),self.q)


def vector(group):
    return {i:2*b-1 for i,b in group}


def acquire_groups(ids, maximum, log, exponent=0):
    groups = probe(ids,maximum,log,exponent)
    if sum(map(len,groups)) != len(ids):
        return ()
    output = []
    for group in groups:
        z = vector(group)
        high = maximum(tuple(z.get(i,0) for i in ids))+sum(1-b for i,b in group)
        d = 2*high-len(group)
        if not 0 <= d < len(group):
            return ()
        output.append((group,d))
    return tuple(output)


def generators(fields, groups, arbitrary):
    free = []
    charged = []
    for group,d in groups:
        w = vector(group)
        if not d:
            free.append(w)
        elif d <= 13:
            charged.append((d,w))
        if arbitrary:
            # Equal oriented field columns must get identical coefficients
            # in any winning test, since swapping two bits costs at most 13.
            parts = defaultdict(dict)
            for i,s in w.items():
                signature = tuple((row.get((i,),0)*s)%q
                                  for q in (3,5) for row in fields[q])
                parts[signature][i] = s
            for v in parts.values():
                if len(v) <= 13 and len(v) < len(w):
                    charged.append((len(v),v))
    return free, charged


def halves(atoms, limit):
    """Sorted multisets. No need to cancel at a split of the two lists."""
    def grow(start, path, cost, residual):
        yield path,cost,residual
        if len(path) == limit:
            return
        for i in range(start,len(atoms)):
            d,u = atoms[i]
            if cost+d <= 13 and (not path or i != (path[-1]^1)):
                yield from grow(i,path+(i,),cost+d,add(dict(residual),u,1,15))
    yield from grow(0,(),0,{})


def one(fields, ids, groups, *, arbitrary=False, stats=None):
    """Return a certified pair of affine rows or None. Group entries are
    ((name, positive_bit), ...) with the corresponding nonnegative width.
    """
    if not ids or any(i < 0 for i in ids):
        return None
    if sorted(i for g,d in groups for i,s in g) != sorted(ids):
        return None
    if any(not g or d < 0 or d >= len(g) or (d+len(g))%2 for g,d in groups):
        return None
    free, charged = generators(fields, groups, arbitrary)
    quot = {q:Quotient(q,fields[q],free) for q in (3,5)}

    def reduce(w):
        x,y = quot[3].reduce(w), quot[5].reduce(w)
        return {i:crt(x.get(i,0),y.get(i,0))%15 for i in x.keys()|y.keys()}

    def syndrome(w):
        return {i:v for i,v in reduce(w).items() if i >= -1}

    def key(x):
        return tuple(sorted(x.items()))

    def lift(path,h):
        v = {-1:h}
        for j in path:
            add(v,charged[j//2][1],1-2*(j%2))
        z = reduce(v)
        assert all(i < -1 for i in z)
        for i,a in z.items():
            add(v,free[-2-i],(a+7)%15-7)
        w = tuple(v.get(i,0) for i in ids)
        rhs = certify(fields,ids,w)
        if rhs is None:
            return None
        assert all((2*rhs[q]-sum(map(abs,w))-h)%q == 0 for q in (3,5))
        return w,rhs

    atoms = []
    for d,w in charged:
        z = syndrome(w)
        atoms.extend(((d,z),(d,add({},z,-1,15))))
    table = [dict() for _ in range(14)]
    for path,d,z in halves(atoms,6):
        table[d].setdefault(key(z),path)
    if stats is not None:
        stats.update(free=len(free), charged=len(charged),
                     retained=sum(map(len,table)),right=0)
    miss = [{h for h in range(15) if all((j-h)%15 for j in range(-d,d+1,2))}
            for d in range(14)]
    constants = [syndrome({-1:i}) for i in range(15)]
    for path,d,z in halves(atoms,7):
        if stats is not None:
            stats['right'] += 1
        opposite = [key(add(add({},z,-1,15),v,-1,15)) for v in constants]
        for e in range(14-d):
            if table[e]:
                for h in sorted(miss[d+e]):
                    u = table[e].get(opposite[h])
                    if u is not None:
                        return lift(u+path,h)
    return None


def trial(tables, length, log, arbitrary, exponent):
    if tables is None:
        return False
    try:
        field = {q: moments(tables,q) for q in (3,5)}
        for ids in chain(untyped(tables), progressions(length)):
            def maximum(w):
                return max(raw_values(tables,length,ids,w), default=0)
            data = {}
            groups = acquire_groups(ids,maximum,data,exponent)
            if not groups:
                continue
            fields = {q:space.on(ids) for q,space in field.items()}
            result = one(fields,ids,groups,arbitrary=arbitrary,stats=data)
            if result is not None and not screen(tables,length,ids,result):
                log.update(tuple=ids, **data)
                return False
    except EmptyTable:
        return False
    return True


def read(m, s, p, t, log, *, arbitrary=False, exponent=0):
    from read_one_integer_from_numbered_syndrome_rows import layouts
    for layout, (tensor, marker) in layouts(m,s,p,t):
        tries = log[layout] = {0:{},1:{}}
        length = max(max(k) for k in tensor)+1
        live = [b for b in range(2)
                if trial(pin_tests(tensor,marker,b),length,tries[b],arbitrary,exponent)]
        if len(live) == 1:
            return live[0]
    return None
