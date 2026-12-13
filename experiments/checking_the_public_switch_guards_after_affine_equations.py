"""Pull public equations back to the switched graph pigeonhole system.

Only check the polynomial map and compensation on the small graph.
The graph in this test is too small to invoke the degree lower bound.
"""

from functools import reduce
from itertools import combinations, product
from operator import xor
from random import Random

from rechecking_the_cubic_encoder_after_a_tentative_sat_pin import Pigeons


ZERO = frozenset()
ONE = frozenset([0])


def times(a,b):
    result = set()
    for x in a:
        for y in b:
            result.symmetric_difference_update([x|y])
    return frozenset(result)


def instance(sign,mask,m=2,width=12):
    g = Pigeons(sign,3,1,0)
    del g.rows[7],g.where[7]
    value = {j:ONE if v else ZERO for j,v in g.genuine().items()}

    def new(f=ZERO):
        j = g.new(None)
        value[j] = f
        return j

    def var():
        j = new()
        value[j] = frozenset([1<<j])
        return j

    source = []
    residual = set()
    pads = new(),new()
    source.extend((2 if sign else -2,u*pads[0],v*pads[1])
                  for u,v in product((-1,1),repeat=2))
    z,k,l = new(),new(),new()
    source.extend(tuple(-v if b else v for b,v in zip(p,(z,k,l)))
                  for p in product(range(2),repeat=3) if any(p))

    switches = []
    for j in range(m+1):
        live = mask>>j&1
        s = new(ONE if live else ZERO)
        switches.append(s)
        edges = [[var() if live else new() for _ in range(3)] for _ in range(4)]
        for a,b,c in edges:
            y = new(value[s]^(value[a] if live else ZERO))
            source.extend([(-s,a,y),(-y,b,c),(-y,s,z),(-y,-a,z)])
            source.extend((s,-x,z) for x in (a,b,c))
            if live:
                residual.add(times(ONE^value[a],times(ONE^value[b],ONE^value[c])))
        for group in edges+list(zip(*edges)):
            for a,b in combinations(group,2):
                source.append((-a,-b,z))
                if live:
                    residual.add(times(value[a],value[b]))
    for s,t in combinations(switches,2):
        w = [new() for _ in range(3)]
        for a in w:
            source.extend([(-a,s,z),(-a,t,z)])
        for p in product(range(2),repeat=3):
            if sum(p)%2:
                source.append(tuple(-a if b else a for a,b in zip(w,p)))
    bank = [var() if mask&1 else new() for _ in range(width)]
    source.extend((switches[0],z,-x) for x in bank)
    for a,b,c in source:
        h = new(value[abs(a)]^(ONE if a>0 else ZERO))
        g.put(None,(1,a,h))
        g.put(None,(-h,b,c))
    names = g.labels()

    def observed(row):
        f = ONE
        for i,b in row.items():
            f = times(f,value[i]^(ZERO if b else ONE))
        return f

    labels = [observed(record) for record in names]
    assert all(mono.bit_count()<=3 for f in labels for mono in f)
    assert len(labels)==2*g.n+7*len(g.rows)
    for i in range(0,2*g.n,2):
        assert labels[i]^labels[i+1]==ONE
    active = []
    for i in range(2*g.n,len(labels),7):
        f = reduce(xor,labels[i:i+7],ONE)
        if f:
            active.append(f)
    assert set(active)==residual and len(active)==len(residual)
    for record,f in zip(names,labels,strict=True):
        for i,b in record.items():
            assert times(f,labels[2*(i-1)+1-b])==ZERO
    return labels,bank,switches


def sums(rows,f):
    return [reduce(xor,(term for term,bit in zip(f,row,strict=True) if bit),ZERO)
            for row in rows]


def compensate(response,rows,rhs,bank):
    ids = [1<<j for j in bank]
    mask = sum(ids)
    assert all(x&mask==0 or x in ids for f in response for x in f)
    pivot = {}
    for f,r in zip(sums(rows,response),rhs,strict=True):
        p = f^r
        while p:
            x = max((x for x in p if x&mask),default=0)
            if not x:
                return None
            if x not in pivot:
                pivot[x] = p
                break
            p ^= pivot[x]
    if len(pivot)!=len(rows):
        return None
    sol = {}
    for x in sorted(ids):
        f = pivot.get(x,ZERO)
        sol[x] = reduce(xor,(sol.get(y,frozenset([y])) for y in f if y!=x),ZERO)
    result = [reduce(xor,(sol.get(y,frozenset([y])) for y in f),ZERO) for f in response]
    assert sums(rows,result)==rhs
    assert not any(x&mask for f in result for x in f)
    assert all(y.bit_count()<=3 for f in result for y in f)
    return result


if __name__=="__main__":
    for sign in (0,1):
        rng = Random(380+sign)
        honest,_,_ = instance(sign,0)
        cases = [instance(sign,1+2*k) for k in range(4)]
        rows = [rng.randbytes(len(honest)) for _ in range(6)]
        rows = [bytes(x%2 for x in row) for row in rows]
        genuine = sums(rows,honest)
        for rhs in (genuine,[x^ONE for x in genuine]):
            for k,(response,bank,sw) in enumerate(cases):
                result = compensate(response,rows,rhs,bank)
                assert result is not None
                assert [result[2*j-1] for j in sw]==[
                    ONE,ONE if k&1 else ZERO,ONE if k&2 else ZERO]
        print("official sign, record count, bank, mixed equations, fake switch choices",
              sign,len(honest),len(bank),len(rows),len(cases))
