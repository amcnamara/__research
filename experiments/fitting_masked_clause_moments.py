"""Exact orbit, planar parity-fiber and masked source moment controls."""
from fractions import Fraction
from itertools import combinations, product
from math import ceil


def bitmask(sites):
    return sum(1 << v for v in sites)


def sign(mask, w):
    return (-1) ** ((mask & w).bit_count() % 2)


def span(vectors):
    space = {0}
    for v in vectors:
        space |= {s ^ v for s in space}
    return space


def orbits(patterns, n):
    shifts = [u for u in range(1 << n) if all(
        {w ^ (u & s) for w in rows} == rows for s, rows in patterns.items())]
    events = []
    for s, rows in patterns.items():
        left = set(rows)
        while left:
            w = min(left)
            orbit = {w ^ (u & s) for u in shifts}
            events.append((s, frozenset(orbit)))
            left -= orbit
    return shifts, events


def terms(event, n):
    s, pat = event
    # 8 times the Fourier coefficient for ternary indicators.
    return {v: a for v in range(1 << n) if v & s == v
            if (a := sum(sign(v, w) for w in pat))}


def compiled_partition(events, updates, u, n, common):
    # Common site is pinned. The remaining private pairs supply triangles.
    z = Fraction(0)
    for g in range(2):
        w0 = g << common
        folded = {}
        constant = 0
        for e, c in zip(events, updates):
            for v, coeff in terms(e, n).items():
                variable = v & ~(1 << common)
                scaled = c * coeff * sign(v, w0)
                if variable:
                    folded[variable] = folded.get(variable, 0) + scaled
                else:
                    constant += scaled
        assert all(v.bit_count() <= 2 for v in folded)
        # One common vertex to all triangles. Its fair root duplicates each cut.
        total = Fraction(0)
        for root in range(2):
            for reduced in range(1 << (n-1)):
                transformed = ((reduced << 1) ^ (((1 << n)-2) if root else 0))
                total += u ** sum(c*sign(v, transformed) for v,c in folded.items())
        z += u**constant * total/2
    return z


def check_projected():
    scopes = [(0,1,2),(0,3,4)]
    pairs = [bitmask(s) for s in scopes]
    controls = 0
    u = Fraction(17,16)
    for f,g in ((0,0),(3,1),(5,7),(6,4)):
        def local(s, f):
            return sum((f>>i & 1) << v for i,v in enumerate(s))
        patterns = {p:{local(s,w)} for s,p,w in zip(scopes,pairs,(f,g))}
        group, events = orbits(patterns,5)
        assert group == [0]
        for a,b in product(range(-2,3),repeat=2):
            def partition(counts):
                return sum(u**sum(8*c*int((w & s) in pat) for (s,pat),c in zip(events,counts))
                           for w in range(32))
            direct = partition([a,b])
            assert compiled_partition(events,[a,b],u,5,0) == direct
            tilted = compiled_partition(events,[a+1,b],u,5,0)
            numerator = sum(u**sum(8*c*int((w & s) in pat) for (s,pat),c in zip(events,[a,b]))
                            for w in range(32) if (w & events[0][0]) in events[0][1])
            assert (tilted / direct-1)/(u**8-1)==numerator/direct
            controls += 2
    return controls


def fit(events,y,n,epsilon):
    u = 1+Fraction(1,ceil(8/epsilon))
    ratio = u**8
    wts = [Fraction(1) for _ in range(1<<n)]
    tests = [[(w&s) in pat for w in range(1<<n)] for s,pat in events]
    for update in range(ceil(3*n/epsilon**2)+2):
        z = sum(wts)
        means = [sum(v for v,ok in zip(wts,row) if ok)/z for row in tests]
        bad = [i for i,a in enumerate(means) if abs(a-y[i]) > epsilon]
        if not bad:
            return update,means
        i = max(bad,key=lambda i:abs(means[i]-y[i]))
        multiplier = ratio if means[i]<y[i] else 1/ratio
        wts = [v*multiplier if ok else v for v,ok in zip(wts,tests[i])]
    return None


def check_fit():
    scopes=[bitmask((0,1,2)),bitmask((1,2,3)),bitmask((0,2,3))]
    patterns={s:{0,s} for s in scopes}
    shifts,events=orbits(patterns,4)
    assert shifts == [0,15]
    assert all(all(v.bit_count()%2==0 for v in terms(e,4)) for e in events)
    eps=Fraction(1,10)
    params=(Fraction(1,8),Fraction(3,5),Fraction(4,5))
    steps=[]
    for mix in params:
        y=[mix*int((6&s) in rows)+(1-mix)*Fraction(len(rows),8) for s,rows in events]
        result = fit(events,y,4,eps)
        assert result is not None
        nsteps,means=result
        assert all(abs(a-b)<=eps for a,b in zip(means,y))
        steps.append(nsteps)
    bad=orbits({7:set(range(8))},3)[1]
    assert bad==[(7,frozenset(range(8)))]
    assert fit(bad,[0],3,Fraction(1,2)) is None
    return steps


def check_five_sites():
    def expand(triple):
        vals=list(product(range(2),repeat=3))
        sites=bitmask([v for v,neg in triple])
        forbidden={sum(bit << v for bit,(v,neg) in zip(w,triple)) for w in vals
                   if len({bit ^ neg for bit,(_,neg) in zip(w,triple)})==1}
        return sites,forbidden
    rows=[((0,0),(3,1),(1,0)),((0,0),(3,1),(1,1)),
          ((1,0),(4,1),(2,0)),((1,0),(4,1),(2,1)),
          ((0,0),(3,1),(2,0)),((0,0),(3,1),(4,0)),((1,0),(4,1),(0,0))]
    tested=0
    for neg in product(range(2),repeat=3):
        allrows=[tuple(enumerate(neg))]+rows
        gates=[expand(t) for t in allrows]
        patterns={}
        for s,pat in gates:
            patterns.setdefault(s,set()).update(pat)
        shifts,events=orbits(patterns,5)
        assert shifts == [0,31]
        masks={v for e in events for v in terms(e,5)}-{0}
        assert masks=={bitmask(p) for p in combinations(range(5),2)}
        for w in range(8):
            costs=[]
            for yz in range(4):
                full=w | (yz<<3)
                fail=sum((full&s) in pat for s,pat in gates)
                costs.append(fail)
                tested+=1
            old=int((w&gates[0][0]) in gates[0][1])
            assert min(costs)==old
            assert costs[w&3]==old
            assert costs.count(old)==1
    return tested


def check_shared_fano():
    left=span([1,2,4])-{0,1}
    right=span([1,8,16])-{0,1}
    # Punctured block plus the other block's e+s, after contracting e.
    for e in right:
        quotient=lambda v:min(v,v^e)
        seven={quotient(v) for v in left}|{quotient(e^1)}
        assert len(seven)==7 and span(seven)==seven|{0}
    assert {v & ~1 for v in left|right}=={2,4,6,8,16,24}
    return len(right)


def check_messages():
    # One parent joins three overlapping Walsh spans, each with a local cycle.
    leaves = [(1,2,3,4),(4,8,12,16),(1,16,17,32)]
    universe = {v for leaf in leaves for v in leaf}
    assert len(universe) == 9
    inputs = range(1<<6)
    def prepare(keys, phase):
        vs = span(keys)
        boundary = sorted(vs & span(universe-set(keys)))
        records = {}
        for w in inputs:
            obs = tuple(sign(v,w) for v in keys)
            item = tuple(sign(v,w) for v in boundary)
            records[obs] = (w,item)
        messages = {}
        for obs,(w,item) in records.items():
            weight = Fraction(3,2)**sum(phase[v]*sgn for v,sgn in zip(keys,obs))
            messages[item] = messages.get(item,0)+weight
        return boundary,messages
    checked=0
    for trial in range(7):
        phase={v:(v+trial*v*v)%7-3 for v in universe}
        for a in range(3):
            for b in range(a):
                left=leaves[a]
                right=leaves[b]
                # Assign shared masks to only one leaf. The sharings that remain
                # here are in their linear spans even without a duplicated item.
                left=tuple(v for v in left if v not in right)
                parent=left+right
                keys1,table1=prepare(left,phase)
                keys2,table2=prepare(right,phase)
                keysp,expected=prepare(parent,phase)
                observed={}
                pairs={}
                for w in inputs:
                    value=lambda keys:tuple(sign(v,w) for v in keys)
                    pairs[value(keys1),value(keys2)] = value(keysp)
                for (i,j),pkey in pairs.items():
                    observed[pkey]=observed.get(pkey,0)+table1[i]*table2[j]
                assert observed==expected
                checked+=len(expected)
    return checked


if __name__=='__main__':
    print('Planar fiber sums and marginals:',check_projected())
    print('Feasible fit update counts plus infeasible cap:',check_fit())
    print('Joined boundary partition entries:',check_messages())
    print('Five-site lifts and punctured Fano minor contractions:',check_five_sites(),check_shared_fano())
