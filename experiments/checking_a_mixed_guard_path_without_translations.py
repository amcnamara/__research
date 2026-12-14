"""Independent small truth set checks of degree transport and covering."""
from itertools import combinations
from transporting_readouts_under_public_affine_retractions import (
    choose,bits,insert,normal,product_term,linear_chart,mixed,restrict,saturated,pullback,
    witness,evaluate,values,units,terms)
from closed_public_products_below_the_last_degree import operators
from readout_frontier import moments


def testbits(n,v):
    return [(sum(1<<x for x in range(1<<n) if (x&h).bit_count()%2==b),h)
            for h in range(1<<n) if v==0 or (v&h).bit_count()%2 for b in [0,1]]


def permute(op):
    return lambda y:sum(1<<op(b.bit_length()-1) for b in bits(y))


def binary_charts(n,S):
    """Close displayed point sets under translations and elementary shears."""
    U = units(n)
    ops = [permute(lambda x,a=a:x^a) for a in U]
    ops += [permute(lambda x,a=a,b=b:x^a if x&b else x)
            for a in U for b in U if a!=b]
    live = list(S)
    while live:
        x = live.pop()
        for op in ops:
            z = op(x)
            if z not in S:
                S.add(z)
                live.append(z)
    return S


def exhaustive():
    old = {1}
    for n in range(1,5):
        # All last extensions by one guarded site, then all affine charts.
        tests = testbits(n-1,0)
        allsets = binary_charts(n,{x|((x&t)<<(1<<(n-1)))
                                   for x in old for t,_ in tests})
        passed = 0
        covered = set()
        for v in range(1,1<<n):
            move = permute(lambda x:x^v)
            low = v&-v
            proj = permute(lambda x:(x&(low-1))|((x>>1)&-low))
            ts = testbits(n,v)
            upstairs = sum(1<<j for j in range(1<<n) if j&low)
            for y in allsets:
                must_stay = y&~move(y)
                good = []
                for mask,_ in ts:
                    if mask&must_stay:
                        continue
                    # Projection along v gives the same tail for either section.
                    # Remove a coordinate seeing v only after quotienting by it.
                    first = y&~mask
                    high = first&upstairs
                    tail = proj(first^high^move(high))
                    assert tail in old
                    passed += 1
                    good.append(y&mask)
                if any(not (p&q) for p in good for q in good):
                    covered.add(y)
        assert covered==allsets
        assert (len(allsets),passed)==[(3,4),(15,96),(247,4256),(37815,903360)][n-1]
        print("truth sets",n,len(allsets),passed,flush=True)
        old = allsets

def inspect(n,Y):
    trial = {}
    for v in range(1,1<<n):
        must_stay = Y&~permute(lambda x:x^v)(Y)
        good = [Y&m for m,h in testbits(n,v) if not m&must_stay]
        if good:
            trial[v] = (len(good),sum(not p&q for p in good for q in good))
    return trial


def adverse():
    # Points are found only by independent enumeration.
    n = 8
    F = [{1,9,17,33},{2,6,10,18,34},{4,20,36,68},{72},{48},{96},{128,129}]
    q = {64,80,68}
    assert [x for x in range(1<<n) if not values(F,x) and evaluate(q,x)]==[64]
    G = mixed(n,F,37)
    r,u,v = linear_chart(n,[q,{128},{0,1,2,16}],37)
    assert u=={32,1,64,4,8} and v=={0,16,32,128}
    for pins in ([],[u],[u,v]):
        d,A,lift = restrict(n,G,pins)
        o = pullback(d,r,lift)
        xs = [x for x in range(1<<d) if not values(A,x)]
        table = {}
        ts = terms(d,2)
        for x in xs:
            insert(table,moments(x,ts))
        ranks = [len(ts)-len(table)]
        M = saturated(d,A)
        ranks.append(len(M))
        ranks.append(len(saturated(d,restrict(n,saturated(n,G),pins)[1])))
        ranks.append(len(ts)-sum(y.bit_count()<=2 for y in operators(d,4,A)[0]))
        keep = sum(evaluate(o,x) for x in xs)
        assert (keep,ranks)=={8:(1,[8]*4),7:(1,[6]*4),6:(0,[8,7,7,8])}[d]
        assert witness(d,M,o)
        print('adverse',d,len(xs),keep,ranks,witness(d,M,o))
        if d==6:
            assert inspect(d,sum(1<<x for x in xs))=={14:(1,0),39:(2,0),54:(1,0)}
            assert saturated(d,A+[o^{0}])==[{0}]

def indicators(n,R,tests):
    """Combine affine truth tests while their running product stays affine
    on the unfiltered solution set. R spans its vanishing quadratics."""
    ts = terms(n,2)
    pos = {t:i for i,t in enumerate(ts)}
    piv = {}
    for f in R:
        insert(piv,sum(1<<pos[t] for t in f))
    c = {0}
    for p in tests:
        assert all(t.bit_count()<=1 for t in p)
        row = set()
        for t in p:
            row ^= product_term(c,t)
        value = normal(piv,sum(1<<pos[t] for t in row))
        if value>>(n+1):
            return
        c = {ts[b.bit_length()-1] for b in bits(value)}
        yield c


def dynamic(n,A,depth):
    """Degree through two returned by Boolean PC with the given degree cap."""
    ts = terms(n,depth)
    pos = {t:i for i,t in enumerate(ts)}
    moves = [[pos[x|y] for y in ts if y.bit_count()<depth] for x in units(n)]
    piv = {}
    tasks = [sum(1<<pos[t] for t in f) for f in A]
    while tasks:
        i = insert(piv,tasks.pop())
        if i is not None and ts[i].bit_count()<depth:
            support = [b.bit_length()-1 for b in bits(piv[i])]
            for move in moves:
                r = 0
                for k in support:
                    r ^= 1<<move[k]
                tasks.append(r)
    return [{ts[b.bit_length()-1] for b in bits(r)}
            for i,r in piv.items() if ts[i].bit_count()<=2]


def repeated(m,seed=37):
    """The reader gets the prospective pins in the public chart only."""
    n = 7+4*m
    F = [{1,9,17,33},{2,6,10,18,34},{4,20,36,68},{72},{48},{96}]
    tests = []
    off = {0,1,2,16}
    for j in range(m):
        t,b,c,x = units(n)[7+4*j:11+4*j]
        F += [{t|u for u in off},{b|t,b|x},{c|x}]
        tests.append({t})
        off = {0,t}
    G = mixed(n,F,seed)
    bad,q,*wanted = linear_chart(n,[{64,80,68},{t|x}]+tests,seed)
    R = saturated(n,G)
    reports = []
    for j,f in enumerate(indicators(n,R,wanted),1):
        assert not witness(n,R,f^wanted[j-1])
        d,A,chart = restrict(n,G,[k^{0} for k in wanted[:j]])
        B = saturated(d,A)
        miss = pullback(d,bad,chart)
        assert witness(d,B,miss)
        if m<=2:
            exact = dynamic(d,A,4)
            assert not witness(d,exact,miss)
            seen = {}
            ts = terms(d,2)
            xs = [x for x in range(1<<d) if not values(A,x)]
            for x in xs:
                insert(seen,moments(x,ts))
            assert len(ts)-len(seen)==len(exact)
            assert any(evaluate(q,chart(x)) for x in xs)
            reports.append((len(B),len(exact),len(xs)))
    assert j==m
    if m==1:
        assert reports==[(20,21,56)]
    if m==2:
        assert reports==[(26,27,504),(26,27,224)]
    print("running indicators",n,j,reports,flush=True)


def odd_center():
    triangles = [(0,1,2)]+[(j,3+2*j,4+2*j) for j in range(3)]
    F = [{(1<<i)|(1<<j)} for T in triangles for i,j in combinations(T,2)]
    Y = [x for x in range(512) if not values(F,x)]
    counts = []
    masks = [sum(1<<i for i in T) for T in triangles]
    for m in masks:
        counts.append(sum((v&m).bit_count()%2 and
            all((x&m).bit_count()%2 or not values(F,x^v) for x in Y)
            for v in range(512)))
    assert len(Y)==54 and counts==[0,2,2,2]
    assert sum(all((x&m).bit_count()%2 for m in masks) for x in Y)==12
    for seed,w in [(37,274),(13,14)]:
        G = mixed(9,F,seed)
        q, = linear_chart(9,[{1,2,4}],seed)
        assert choose(9,G,q)[:2]==("verified",w)
    print("odd center",counts)


if __name__=="__main__":
    adverse()
    exhaustive()
    for m in range(1,5):
        repeated(m)
    odd_center()
    # Independent free bits do not collapse to an affine prefix product.
    assert list(indicators(2,[],[{1},{2}]))==[{1}]
