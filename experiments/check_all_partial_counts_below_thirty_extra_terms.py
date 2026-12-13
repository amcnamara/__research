"""All sign patterns, small shifts and departures on the three-pool control."""
from functools import cache
from itertools import combinations_with_replacement, product
from random import Random
import numpy as np

from comparing_gram_totals_before_and_after_one_group_is_doubled import propose
from global_moment_test_for_a_prescribed_cubic_syndrome import gram_screen


@cache
def flows(budget):
    states = set()
    for pa,na,pb,nb in product((0,1), repeat=4):
        moving = pa+na+pb+nb
        if moving > budget:
            continue
        for a,b,c,d in product(range(16), repeat=4):
            empty = 13+moving-a-b-c-d, a+b-pa-na, c+d-pb-nb
            if min(empty) < 0:
                continue
            pos = 15-pa-pb+a+c, 15-a+pa, 15-c+pb
            states.add((pos,empty))
    exact = np.array(sorted(states),dtype=np.int32)
    print('Outward limit, distinct states',budget,len(exact))
    return exact[:,0,:], exact[:,0,:]+exact[:,1,:]


SIZES = np.array([43,30,30])


@cache
def extremal(budget, flags, fixed):
    # Each list covers either all or none of a pool, so site permutations
    # realize any admissible positions of the fixed ones and zeros there.
    low, high = flows(budget)
    lower = np.maximum(low, [fixed.count((i,1)) for i in range(3)])
    upper = np.minimum(high, SIZES-[fixed.count((i,0)) for i in range(3)])
    ok = np.all(lower<=upper,axis=1)
    pos, neg = np.maximum(flags,0), np.maximum(np.negative(flags),0)
    a = lower@pos + (SIZES-upper)@neg
    b = upper@pos + (SIZES-lower)@neg
    return int(a[ok].min()), int(b[ok].max())


def interval(flags, shifts=(), budget=1):
    """Extrema. Convex mixtures fill in between for the real tests."""
    bounds = []
    for bits in product((0,1),repeat=len(shifts)):
        fixed = tuple(sorted((i,b) for (i,d),b in zip(shifts,bits)))
        adjust = 15*sum(d*b for (i,d),b in zip(shifts,bits))
        lo,hi = extremal(budget,flags,fixed)
        bounds.append((lo+adjust, hi+adjust))
    return min(x for x,y in bounds), max(y for x,y in bounds)


def hits(flags, shifts=(), budget=1):
    lo,hi = interval(flags,shifts,budget)
    return [w for w in range(lo,hi+1) if (w+flags[0]**2)%15==0]


def all_queries():
    # These shapes even allow two distinct +/- shifts when the coefficient
    # costs happen to add to more than the admitted 29. +/-2 uses one site.
    spare = list(product(range(3),(-1,1)))
    shifts = [()]+[(v,) for v in product(range(3),(-2,-1,1,2))]
    shifts += list(combinations_with_replacement(spare,2))
    count = changed = 0
    for v in product((-1,0,1),repeat=3):
        k = 15*sum(abs(j) for j in v)
        for extra in shifts:
            p = sum(max(0,x) for _,x in extra)
            q = sum(max(0,-x) for _,x in extra)
            if v[0] == 0:
                expected = range(k-15*q,k+15*p+1,15)
            elif len(set(v)) == 1:
                expected = range(k+14-15*q,k+15*p,15)
            else:
                expected = range(k-1-15*q,k+15*p+15,15)
            assert hits(v,extra) == list(expected), (v,extra,hits(v,extra))
            count += 1
        changed += hits(v,budget=1) != hits(v,budget=2)
    assert (count,changed)==(918,10)
    print('Profiles incl. excess shifts, changed base patterns at two departures',count,changed)
    for b in (1,-1):
        assert hits((1,b,0)) == [29,44]
        assert hits((1,b,0),budget=2) == ([29,44] if b>0 else [14,29,44,59])
        # Off-list, doubled and honest CRT queries.
        for w,c in ((28,1),(29,2),(15,1),(58,1)):
            lo,hi = interval((1,b*c,0))
            assert (lo<=w<=hi) == (b<0)
        print('Relative sign, intervals for single and double',b,
              interval((1,b,0)),interval((1,2*b,0)))


def physical_slack():
    for r, expected in ((2,[True,True,True]),(3,[False,True,True]),(4,[False,True,False])):
        tables = {(i,):{(0,),(1,)} for i in range(r-1)}
        results = [gram_screen(tables,r,{},total=(((0,1),)*15,w)) for w in (-1,14,16)]
        print('Actual Gram dimension and results at -1,14,16',r,results)
        assert results == expected


def phase_queries(m):
    rng = Random(12572+m)
    g = [j for j in range(m) for _ in range(30+13*(j==0))]
    rng.shuffle(g)
    ids = tuple(rng.sample(range(10000),len(g)))
    marks = [rng.choice((1,-1)) for _ in ids]
    # The two opposite marker hypotheses have different constants on the
    # same labels. Permute equations independently within each field.
    def equations(root):
        projected = {}
        for q in (3,5):
            rows = []
            for j in range(m):
                row = {(u,):s for u,a,s in zip(ids,g,marks) if a==j}
                row[()] = sum(v<0 for v in row.values()) - root*(j==0)
                rows.append(row)
            rng.shuffle(rows)
            projected[q] = rows
        return projected
    options = [(mode,equations(r)) for mode,r in
               (('transfer',0),('transfer',13),('outside',14),('double',14))]
    raw = dict(zip(ids,zip(g,marks)))
    calls = 0
    for h in product((0,1),repeat=m-1):
        target = tuple(s*(-1 if j and h[j-1] else 1) for j,s in zip(g,marks))
        for mode,projected in options:
            def probe(terms, w):
                nonlocal calls
                calls += 1
                assert len(terms) == (103 if mode=='double' else 73)
                polarities = {}
                for u,b in terms:
                    j,s = raw[u]
                    val = s*(2*b-1)*(-1 if j and h[j-1] else 1)
                    assert polarities.setdefault(j,val)==val
                a,b = polarities.values()
                assert len(polarities)==2 and 0 in polarities
                # The computed extrema of this two-pool statistic are
                # independent of the other pools by the capacity argument.
                lo,hi = interval((1,a*b*(1+int(mode=='double')),0))
                return lo <= w <= hi
            found = propose(projected,ids,probe,mode)
            assert found in (target,tuple(-x for x in target))
    print('Groups, hidden vectors, modes incl. two honest phases, queries',m,2**(m-1),len(options),calls)
    assert calls == (m-1)*len(options)*2**(m-1)


def numbered_queries():
    """Actual shuffled aliases and field rows. Evaluate the probe by its interval."""
    from check_anonymous_charges_with_one_root_departure import Hub, inputs, projected_fields
    from signed_directions_in_several_numbered_field_rows import verify
    from shared_integer_from_numbered_cubic_tables import totals
    p = Hub(0,reverse=1)
    reference = None
    guesses = {}
    for b in (0,1):
        t,ids,(perm,groups) = inputs(p,b,53117)
        eq = projected_fields(t,ids,multiple=True)
        inv = {u:i for i,u in enumerate(perm[:2*p.n])}
        owners = {i:j for j,pool in enumerate(p.sites) for i in pool}
        site = {}
        for u,(positive,_) in zip(ids,groups,strict=True):
            v, = [inv[i] for i in positive if i in inv]
            j = v//2+1
            sign = (v%2)^int(j in p.reversed_sites)
            site[u] = (owners[j-6],sign)
        if reference is None:
            reference = ids,site
        assert (ids,site) == reference
        for mode in (('double','outside') if b else ('transfer',)):
            def probe(terms,w):
                votes = {}
                for i,bit in terms:
                    j,s = site[i]
                    x = (bit == s)
                    assert votes.setdefault(j,x) == x
                a,c = votes.values()
                assert len(votes)==2 and 0 in votes
                factor = 2 if mode == 'double' else 1
                assert len(terms)==43+30*factor
                lo,hi = interval((1,factor if a==c else -factor,0))
                return lo<=w<=hi
            signs = propose(eq,ids,probe,mode)
            assert len({(s == (2*site[u][1]-1)) for u,s in zip(ids,signs,strict=True)})==1
            guesses[mode] = signs
        if b:
            assert len(set(guesses.values())) == 1
            for signs in guesses.values():
                rows = verify(eq,ids,signs)
                assert totals(len(ids),rows) == [14,29,44,59,74,89]
    print("Three proposals on identical shuffled labels",ids[:3],list(guesses))


if __name__ == '__main__':
    all_queries()
    physical_slack()
    for m in (3,5,8):
        phase_queries(m)
    numbered_queries()
