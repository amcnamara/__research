"""Exact SAT loss from the shuffled sparse columns, with arbitrary repeated clauses.

Only the variables' original complementary pairs, in observed coordinates,
are named in the answer.  No pair conflicts or clause groups are given.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product

from quotient_planes_in_anonymous_diagonal_forms import Quotient, plus


def bits(c):
    return tuple(c>>i & 1 for i in range(3))


def distance_signature(c,d):
    """Difference of the records on the lines through 0 and c, direction d."""
    def value(t):
        return int(t in (0,d)) ^ int(t in (c,c^d))
    return (value(0),) + tuple(value(j)^value(0) for j in (1,2,4))


SIGNATURE = {(c,d): distance_signature(c,d) for d in range(1,8) for c in range(8)}
LINES = {r:tuple(j for j in range(1,8) if (j&r).bit_count()%2==0) for r in range(1,8)}


def directions(q,p,chosen):
    """Read a candidate change from the greedy plane basis to literal directions."""
    normals = {}
    for r,line in LINES.items():
        a = q.literal.get(plus(*(chosen[j] for j in line)))
        if a is not None:
            i = q.base[a]
            if i in normals:
                return None
            normals[i] = r,int(i==a)
    if tuple(sorted(normals))!=p.scope:
        return None
    masks = tuple(normals[i] for i in p.scope)
    center = sum(b<<i for i,(_,b) in enumerate(masks))
    mapping = {sum(((r&j).bit_count()%2)<<i for i,(r,_) in enumerate(masks)):j
               for j in range(1,8)}
    if len(mapping)!=7 or 0 in mapping:
        return None
    return center,mapping


def incidences(q):
    """Shared axes get their variable pair from the intersection of scopes."""
    pairs = {}
    for p in q.planes.values():
        m = p.copies()
        for j,i in enumerate(p.basis):
            if p.freq[1<<j]>m:
                pairs[i] = pairs.get(i,set(p.scope)).intersection(p.scope)
    assert all(len(s)==2 for s in pairs.values())
    return pairs


def local(q,p,pairs):
    """Enumerate feasible local corner counts and their shared-column usage."""
    m = p.copies()
    need = {}
    for i,key in enumerate(p.basis):
        if key in pairs:
            k, = set(p.scope)-pairs[key]
            need[1<<p.scope.index(k)] = 1<<i
    simple = all(len(p.atoms[j])==1 for j in range(1,8) if p.freq[j]==m)
    forms = ((0,),)+tuple(q.cols[i] for i in p.scope)
    cache = {}
    def delta(c,d):
        r = SIGNATURE[c,d]
        if r not in cache:
            cache[r] = plus(*(f for f,b in zip(forms,r) if b))
        return cache[r]

    def repeated(c,a,selected):
        # In this candidate's coordinates, collect all lines starting at 0.
        start = {d:plus(selected[j],delta(c,d)) for d,j in a.items()}
        def form(t,d):
            return plus(start[d],delta(t,d))
        def amt(t,d):
            f = form(t,d)
            return q.repetitions.get(f,1) if f in p.atoms[a[d]] else 0
        hist = []
        for t in range(8):
            double = amt(t,3)+amt(t,5)-amt(t^3,6)
            if double<0 or double%2:
                return None
            hist.append(double//2)
        if not hist[c] or sum(hist)!=m:
            return None
        shared = Counter()
        for d,j in a.items():
            counts = Counter()
            for t,k in enumerate(hist):
                if k:
                    counts[form(t,d)] += k
            if any(f not in p.atoms[j] or k>q.repetitions.get(f,1) for f,k in counts.items()):
                return None
            if d in need:
                shared.update(counts)
            else:
                assert sum(counts.values())==p.freq[j]
        return tuple(hist),tuple(sorted(shared.items()))

    variants = set()
    for pick in product(*p.atoms[1:]):
        if plus(*pick)!=(0,):
            continue
        selected = ((),)+pick
        role = directions(q,p,selected)
        if role is None:
            continue
        c,a = role
        if any(a[d]!=j for d,j in need.items()):
            continue
        if simple:
            taken = tuple(sorted((selected[j],m) for j in need.values()))
            if all(q.repetitions.get(f,1)>=m for f,_ in taken):
                variants.add((tuple(m*int(t==c) for t in range(8)),taken))
        else:
            answer = repeated(c,a,selected)
            if answer is not None:
                variants.add(answer)
    assert 1<=len(variants)<=2
    return sorted(variants)


def residual(q,stats=None):
    """Choose the first option as origin. Each variable denotes a switch."""
    pairs = incidences(q)
    balances = {}
    for p in q.planes.values():
        for k,i in enumerate(p.basis):
            if i in pairs:
                for f in p.atoms[1<<k]:
                    balances[f] = q.repetitions.get(f,1)
    default,changes,rows = {},{},defaultdict(dict)
    for s,p in q.planes.items():
        choices = local(q,p,pairs)
        first,ledger = choices[0]
        default[s] = first
        for f,n in ledger:
            balances[f] -= n
        if len(choices)==1:
            continue
        other,alt = choices[1]
        changes[s] = tuple(v-u for u,v in zip(first,other))
        diff = Counter(dict(alt))
        diff.subtract(dict(ledger))
        for f,n in diff.items():
            if n:
                rows[f][s] = n
    assert all(f in rows or n==0 for f,n in balances.items())
    if stats is not None:
        stats.update(scopes=len(default),switches=len(changes),balances=len(rows))
    return default,changes,[(coeff,balances[f]) for f,coeff in rows.items()]


def reduce_bounds(rows):
    """Peel saturated budgets if a Boolean realization is promised."""
    eq = [(dict(a),b) for a,b in rows]
    incident = defaultdict(list)
    for i,(a,_) in enumerate(eq):
        for s in a:
            incident[s].append(i)
    force = {}
    queue = deque(range(len(eq)))
    while queue:
        i = queue.popleft()
        a,b = eq[i]
        low = sum(min(c,0) for c in a.values())
        high = sum(max(c,0) for c in a.values())
        assert low<=b<=high
        if b not in (low,high):
            continue
        for s,c in list(a.items()):
            v = int((b==high)==(c>0))
            assert s not in force
            force[s] = v
            for j in incident[s]:
                row,target = eq[j]
                eq[j] = row,target-v*row.pop(s)
                queue.append(j)
    return force,[(a,b) for a,b in eq if a]


def solve(rows,variables,free=0):
    """Arbitrary rational solution. No search for an integer vertex."""
    basis = {}
    for a,t in rows:
        r = {s:Fraction(c) for s,c in a.items()}
        b = Fraction(t)
        while r:
            i = max(r)
            c = r[i]
            if i not in basis:
                basis[i] = {j:v/c for j,v in r.items() if j!=i},b/c
                break
            r.pop(i)
            p,d = basis[i]
            b -= c*d
            for j,v in p.items():
                r[j] = r.get(j,0)-c*v
                if not r[j]:
                    del r[j]
        else:
            assert not b
    answer = {}
    for s in sorted(variables):
        if s in basis:
            r,b = basis[s]
            answer[s] = b-sum(c*answer[j] for j,c in r.items())
        else:
            answer[s] = Fraction(free)
    assert all(sum(answer[s]*c for s,c in a.items())==b for a,b in rows)
    return answer


def loss_tables(q,stats=None,*,peel=False,free=0):
    h,d,rows = residual(q,stats)
    fixed = {}
    if peel:
        fixed,rows = reduce_bounds(rows)
    if stats is not None:
        stats.update(forced=len(fixed))
    values = fixed | solve(rows,d.keys()-fixed.keys(),free)
    for s,delta in d.items():
        h[s] = tuple(y+values[s]*v for y,v in zip(h[s],delta))
    return h


def loss(histograms,word):
    """word uses the smaller label of each complementary pair as variable."""
    total = sum(hist[sum(word[i]<<j for j,i in enumerate(scope))]
                for scope,hist in histograms.items())
    assert int(total)==total and total>=0
    return int(total)
