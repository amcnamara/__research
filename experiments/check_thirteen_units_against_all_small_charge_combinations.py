"""Compare the search with enumeration of both field spans and bounded lifts."""
from itertools import product
from random import Random

from one_decisive_count_from_independent_demand_intervals import one
from shared_integer_from_numbered_cubic_tables import Space


def equations(q,ids,rows):
    for v in product(range(q),repeat=len(rows)):
        def coeff(i):
            return sum(b*r.get(i,0) for r,b in zip(rows,v))%q
        yield tuple(coeff((i,)) for i in ids), -coeff(())


def profile(ids,groups,w):
    m = dict(zip(ids,w,strict=True))
    width = 0
    for g,d in groups:
        a = sorted((2*b-1)*m[i] for i,b in g)
        k = (len(g)-d)//2
        width += sum(a[-k:])-sum(a[:k])+sum(abs(b) for b in a[k:-k])
    return width


def brute(fields,ids,groups):
    # A swap bounds any within-pool difference by thirteen on a winning
    # row. In a rigid pool translate all entries by the same multiple of
    # fifteen to put the first in [-7,7]. Else each site can change alone.
    signs = {i:2*b-1 for g,d in groups for i,b in g}
    answer = [False,False]
    visited = 0
    for (a,s),(b,t) in product(*(equations(q,ids,fields[q]) for q in (3,5))):
        choices = [[x for x in range(-20,21) if x%3==i and x%5==j] for i,j in zip(a,b)]
        for w in product(*choices):
            visited += 1
            d = profile(ids,groups,w)
            if d>13:
                continue
            off = sum(max(0,-x) for x in w)
            total = sum(map(abs,w))
            assert (total-d)%2==0
            if any((j-off-s)%3==0 and (j-off-t)%5==0
                   for j in range((total-d)//2,(total+d)//2+1)):
                continue
            answer[1] = True
            z = {i:a*signs[i] for i,a in zip(ids,w)}
            if all(len({z[i] for i,b in g})==1 for g,d in groups):
                answer[0] = True
    return answer,visited


def twisted():
    rng = Random(51159)
    ids = (13,40,7,8,122)
    tests = visited = wins = proper = 0
    for i in range(24):
        groups = tuple((tuple((j,rng.randrange(2)) for j in names),d)
                       for names,d in ((ids[:2],0),(ids[2:],1)))
        fields = {}
        for q in (3,5):
            s = Space(q)
            while len(s.rows) < 2:
                r = {(j,):rng.randrange(q) for j in ids}
                # Enforce one duplicate in some of the affine bases.
                if i%3==0:
                    x,y = groups[0][0]
                    r[y[0],] = r[x[0],]*(2*x[1]-1)*(2*y[1]-1)
                t = Space(q)
                for row in s.rows.values():
                    t.add({a:v for a,v in row.items() if a})
                t.add(r)
                if len(t.rows)>len(s.rows):
                    s.add({**r,():rng.randrange(q)})
            fields[q] = s.on(ids)
        expected,cost = brute(fields,ids,groups)
        visited += cost
        wins += sum(expected)
        proper += int(expected[1] and not expected[0])
        for arbitrary in (False,True):
            result = one(fields,ids,groups,arbitrary=arbitrary)
            assert bool(result) == expected[arbitrary]
            if result:
                w,r = result
                d = profile(ids,groups,w)
                m = sum(map(abs,w))
                assert not any(all(u%q==r[q] for q in (3,5))
                               for u in range((m-d)//2,(m+d)//2+1))
            tests += 1
    print('checks, all lifts, wins, site-only',tests,visited,wins,proper,flush=True)


def both_halves():
    # Each group has slack one, and every field vector uses all seven or none.
    ids = tuple(range(21))
    groups = tuple((tuple((j,1) for j in ids[i:i+3]),1) for i in range(0,21,3))
    row = {():-6,**{(j,):1 for j in ids}}
    stats = {}
    w,r = one({q:[row] for q in (3,5)},ids,groups,stats=stats)
    assert all(w) and len(set(w))==1 and abs(w[0])==1 and stats['right']>1
    print('seven charged groups, two halves',stats,r)


def median():
    checked = 0
    for n in range(2,7):
        for k in range(1,n//2+1):
            d = n-2*k
            placements = [p for p in product((-1,1),repeat=n) if abs(sum(p))<=d]
            for w in product(range(-2,3),repeat=n):
                truth = max(sum(a*b for a,b in zip(w,p)) for p in placements)
                c = sorted(w+(0,)*d)[n-k]
                assert truth == d*abs(c)+sum(abs(x-c) for x in w)
                checked += 1
    print('literal placement vs median identities',checked)


if __name__ == '__main__':
    both_halves()
    median()
    twisted()
