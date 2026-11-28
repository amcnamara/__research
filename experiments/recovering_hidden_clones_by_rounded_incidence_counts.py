"""Hidden-fiber and sign-frame controls on a finite exactly pair-mixing matching array."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def refinement(rows, repeats):
    sites = sorted({abs(v) for row in rows for v in row})
    colors = dict.fromkeys(sites,0)
    rounds = 0
    while True:
        counts = {v:Counter() for v in sites}
        for row in rows:
            a,b,c = map(abs,row)
            for v,u,w in ((a,b,c),(b,c,a),(c,a,b)):
                counts[v][tuple(sorted((colors[u],colors[w])))] += 1
        signatures = {v:(colors[v],tuple(sorted((pair,(d+repeats-1)//repeats)
                                                 for pair,d in counts[v].items()))) for v in sites}
        names = {s:j for j,s in enumerate(sorted(set(signatures.values())))}
        updated = {v:names[signatures[v]] for v in sites}
        if len(names) == len(set(colors.values())):
            return updated,rounds
        colors = updated
        rounds += 1


def passes(row, x):
    return len({x[abs(v)] * (1 if v>0 else -1) for v in row}) == 2


def template(n):
    return [(i,i+1,i+2) for i in range(1,n-1)] + [(1,2,4)]


def recognize_path(scopes):
    degree = Counter(v for s in scopes for v in s)
    end, = [v for v,d in degree.items() if d == 1]
    tip, = [s for s in scopes if end in s]
    second,third = sorted(set(tip)-{end}, key=degree.get)
    rev = [end,second,third]
    while len(rev)<len(degree):
        u,v = rev[-2:]
        new, = ({a for s in scopes if u in s and v in s for a in s} - set(rev))
        rev.append(new)
    order = rev[::-1]
    assert set(scopes) == {tuple(sorted(order[i-1] for i in s)) for s in template(len(order))}
    return order


def solve_path(rows,order):
    at = defaultdict(list)
    position = {v:i for i,v in enumerate(order)}
    for row in rows:
        at[max(position[abs(v)] for v in row)].append(row)
    # Scope labels are shifted to positive IDs before calling this function.
    states = {}
    for vals in product((-1,1), repeat=4):
        x = dict(zip(order[:4],vals))
        if all(passes(r,x) for j in range(4) for r in at[j]):
            states[vals[-2:]] = x
    for i in range(4,len(order)):
        nxt = {}
        for (a,b),x in states.items():
            for h in (-1,1):
                ext = x | {order[i]:h}
                if all(passes(r,ext) for r in at[i]):
                    nxt[b,h] = ext
        states = nxt
    return next(iter(states.values()),None)


def multiply(A,x):
    return [sum(a*b for a,b in zip(row,x)) for row in A]


def vote(A,signs):
    return [1 if z>=0 else -1 for z in multiply(A,signs)]


def synchronize(A,T,k):
    n = 2*k
    best = None
    for start in range(n):
        x = [int(j==start) for j in range(n)]
        for _ in range(4*(n-1).bit_length()+8):
            y = multiply(A,x)
            x = [a+T*b for a,b in zip(y,x)]
        den = sum(z*z for z in x)
        if not den:
            continue
        num = sum(a*b for a,b in zip(multiply(A,x),x))
        if best is None or num*best[1] > best[0]*den:
            best = (num,den,x)
    initial = [1 if v>=0 else -1 for v in best[2]]
    signs = initial
    for _ in range(k.bit_length()+1):
        signs = vote(A,signs)
    assert signs == vote(A,signs)
    # An independent test puts genuine errors into the guaranteed cleanup basin.
    noisy = signs.copy()
    for i in (0,1,k,k+1):
        noisy[i] *= -1
    assert vote(A,noisy) == signs
    return signs


def recover(rows,T):
    raw,rounds = refinement(rows,T)
    colors = {v:c+1 for v,c in raw.items()}
    fibers = defaultdict(list)
    for v,c in colors.items():
        fibers[c].append(v)
    sizes = {len(ids) for ids in fibers.values()}
    k, = sizes
    groups = defaultdict(list)
    for row in rows:
        scope = tuple(sorted(colors[abs(v)] for v in row))
        assert len(set(scope)) == 3
        groups[scope].append(row)
    chart = {}
    for scope,group in groups.items():
        for a,b in combinations(scope,2):
            left,right = fibers[a],fibers[b]
            if left[0] in chart and right[0] in chart:
                continue
            position = {v:j for j,v in enumerate(left+right)}
            A = [[0]*(2*k) for _ in range(2*k)]
            for r in group:
                entries = {colors[abs(v)]:v for v in r}
                u,v = entries[a],entries[b]
                i,j = position[abs(u)],position[abs(v)]
                s = 1 if u*v>0 else -1
                A[i][j] += s
                A[j][i] += s
            signs = synchronize(A,T,k)
            for v,h in zip(left+right,signs):
                chart.setdefault(v,h)
    decoded = []
    for scope,group in groups.items():
        totals = [0,0]
        for row in group:
            signs = {colors[abs(v)]: chart[abs(v)]*(1 if v>0 else -1) for v in row}
            for j,c in enumerate(scope[1:]):
                totals[j] += signs[scope[0]]*signs[c]
        assert all(totals)
        decoded.append((scope[0],*(c if z>0 else -c for c,z in zip(scope[1:],totals))))
    order = recognize_path(groups)
    x = solve_path(decoded,order)
    assert x is not None and all(passes(r,x) for r in decoded)
    return colors,chart,{v:x[c]*chart[v] for v,c in colors.items()},rounds


def fixture(n,k,rng,mixed):
    base = template(n)
    if mixed:
        known = {i:rng.choice((-1,1)) for i in range(1,n+1)}
        base = [tuple(v*known[v]*s for v,s in zip(row,rng.choice(
            [s for s in product((-1,1),repeat=3) if len(set(s))==2]))) for row in base]
    labels = list(range(1,n*k+1))
    rng.shuffle(labels)
    hidden = {v:rng.choice((-1,1)) for v in labels}
    old = {v:1+j//k for j,v in enumerate(labels)}
    full = []
    for r in base:
        for s,t,a in product(range(k),repeat=3):
            row = []
            for v,shift in zip(r,(0,s,t)):
                u = labels[(abs(v)-1)*k+(a+shift)%k]
                row.append(u*hidden[u]*(1 if v>0 else -1))
            phase = rng.choice((-1,1))
            rng.shuffle(row)
            full.append(tuple(phase*v for v in row))
    rng.shuffle(full)
    removed = Counter()
    changed = set()
    retained = []
    bad = 0
    for r in full:
        ids = set(map(abs,r))
        if all(removed[v]<2 for v in ids):
            removed.update(ids)
            continue
        if changed.isdisjoint(ids):
            changed.update(ids)
            bad += 1
            r = (-r[0],r[1],r[2])
        retained.append(r)
    colors,chart,word,rounds = recover(retained,k*k)
    assert len(set(colors.values())) == n
    classes = {}
    signs = {}
    for v,i in old.items():
        assert classes.setdefault(i,colors[v]) == colors[v]
        assert signs.setdefault(i,chart[v]*hidden[v]) == chart[v]*hidden[v]
    failures = sum(not passes(r,word) for r in retained)
    assert bad>0 and max(removed.values())==2 and failures<=bad
    if not mixed:
        # Twice each signed Gram entry is an integer for the three-vector simplex.
        gram8 = 0
        for r in retained:
            gram8 += 2
            for u,v in combinations(r,2):
                inner = 2 if old[abs(u)]%3==old[abs(v)]%3 else -1
                gram8 += inner*hidden[abs(u)]*hidden[abs(v)]*(1 if u*v>0 else -1)
        assert gram8<0
    return len(retained),bad,failures,rounds


def naming_control(old_rows):
    used = sorted({abs(v) for row in old_rows for v in row})
    n = len(used)
    assert used == list(range(1,n+1))
    degree = max(Counter(abs(v) for r in old_rows for v in r).values())
    h = 2*degree+12
    m = len(old_rows)
    markers = [(n+a,n+b,n+c) for a,b,c in template(2*h*n)]
    connectors = [(v,n+2*i+1,n+2*i+2) for v in used for i in range((v-1)*h,v*h)]
    rows = old_rows+markers+connectors
    assert len(rows) == m+3*h*n-1
    colors,_ = refinement(rows,1)
    assert len(set(colors.values())) == (2*h+1)*n
    alternating = {n+i+1:(-1)**i for i in range(2*h*n)}
    best = len(rows)
    for vals in product((-1,1),repeat=n):
        x = dict(zip(used,vals))
        old_loss = sum(not passes(r,x) for r in old_rows)
        ext = x | alternating
        assert all(passes(r,ext) for r in markers+connectors)
        best = min(best,old_loss)
    # Exact lifted vector objective is a positive multiple of this rational.
    # Entries below are twice the true Gram entries of the proposed unit vectors.
    relaxed8 = 0
    for r in rows:
        relaxed8 += 2
        for a,b in combinations(r,2):
            if abs(a)>n and abs(b)>n:
                relaxed8 += 2 if (abs(a)-abs(b))%3 == 0 else -1
    assert relaxed8 == 2*m+4-h*n and relaxed8<0
    return best,len(rows),len(colors),relaxed8


def check_distinct_scope_conversion():
    fano = [tuple(1+(i+j)%7 for j in (0,1,3)) for i in range(7)]
    u,v,_ = fano[0]
    penalties = {}
    for values in product((-1,1),repeat=7):
        x = dict(enumerate(values,1))
        disagreement = sum(not passes(row,x) for row in fano[1:])
        key = x[u],x[v]
        penalties[key] = min(disagreement,penalties.get(key,7))
    assert all((penalty==0)==(a==b) for (a,b),penalty in penalties.items())
    # These four rows share one scope and forbid all four complementary pairs.
    repeated = [(1,b*2,c*3) for b,c in product((-1,1),repeat=2)]
    assignments = [dict(enumerate(signs,1)) for signs in product((-1,1),repeat=3)]
    for old in assignments:
        total = 0
        for row in repeated:
            best = min(int(not passes(row,new))
                       +sum(penalties[old[i],new[i]] for i in old) for new in assignments)
            assert best == int(not passes(row,old))
            total += best
        assert total == 1


def controls():
    check_distinct_scope_conversion()
    rng = Random(1521)
    for n in range(8,35):
        scopes = template(n)
        cs,_ = refinement(scopes,1)
        assert len(set(cs.values())) == n
        assert recognize_path(scopes) == list(range(1,n+1))
    for off,expected in (((0,1,3),False),((0,1,2),True)):
        rows = [tuple(1+(i+j)%7 for j in off) for i in range(7)]
        cs,_ = refinement(rows,1)
        assert len(set(cs.values())) == 1
        possible = any(all(passes(r,x) for r in rows)
                       for x in (dict(enumerate(vals,1)) for vals in product((-1,1),repeat=7)))
        assert possible == expected
        loss,count,size,relaxed8 = naming_control(rows)
        assert (loss == 0) == expected
        print(f"naming path: {count} rows, all {size} site colors distinct, "
              f"old optimum {loss}, feasible SDP objective {relaxed8}/8")
    for mixed in (False,True):
        retained,bad,loss,rounds = fixture(12,13,rng,mixed)
        print(f"{retained} retained rows; {rounds} refinement rounds; {bad} corruptions; "
              f"{loss} returned failures; all 156 switches recovered up to class phases")


if __name__ == '__main__':
    controls()
