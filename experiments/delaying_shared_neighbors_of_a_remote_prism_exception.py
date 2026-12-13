"""No degree cap on one unit site z outside the marker neighborhoods.

At both roots postpone the direct unit contacts of z. In later calls a path
either keeps all those sites or goes through one, with a degree deficit.
"""
from dataclasses import replace
from fractions import Fraction as F
from functools import lru_cache
from math import prod

from five_steps_between_seven_contact_prism_flags import (
    GRID,S,least,terminal,propagate,intercept,ReceivedJoin,RotationFactors,
    active_graph,marker_bounds,
)

DEPTH = 18
Q = 28
ROOT = F(224,100)


def widths(depth=DEPTH,*,multiplicity=1):
    # For two twin sites, every contact loses an extra incident edge
    # after their nonempty states are collapsed to a single weighted site.
    assert multiplicity in (1,2,3)
    extra = int(multiplicity>1)
    r0 = 1<<(4-extra)
    def powers(f):
        return tuple(least(lambda c:c**Q*f.denominator**i>=S**Q*f.numerator**i,
                           cap=(1+multiplicity)*S)
                     for i in range(Q+1))

    def high(*caps):
        return tuple(map(max,zip(*caps,strict=True)))

    def product(caps):
        assert len(caps)<=5
        return tuple(prod(row)*S**(6-len(caps)) for row in zip(*caps,strict=True))

    paid = powers(F(3,2))
    exceptional = [powers(1+multiplicity*F(r0,r0+1)**r) for r in range(10)]
    end = terminal(5,Q=Q)

    @lru_cache(None)
    def next_cap(recurrence):
        return propagate(recurrence,end,Q=Q)

    unit = high(end,paid)
    base = unit
    direct = [end]*10
    repeated = [end]*5
    rest = [unit]*6
    for _ in range(depth-1):
        old = base
        base = high(paid,next_cap(product([old]*5)))
        new_rest = []
        for r in range(6):
            options = [product(direct[r:r+i]+repeated[:j]+[rest[r]]*(5-i-j))
                       for i in range(6) for j in range(min(5-i,r)+1)]
            new_rest.append(high(paid,next_cap(high(*options))))
        rest = new_rest
        direct = [next_cap(product([old]*(4-extra)+[z])) for z in exceptional]
        repeated = [next_cap(product([old]*(3-extra)+[z])) for z in exceptional[:5]]

    def arm(i,j,c):
        # i, j private unit contacts per end, c common. First comes the
        # subgraph where all min(5,i+j+c) reserved vertices are still paid.
        factors = ([rest[min(5,i+j+c)]]*(5-i-c)+direct[j+c:j+c+i]
                   +repeated[:c])
        assert len(factors)==5
        return intercept(product(factors),root=ROOT,Q=Q)

    data = {}
    for c in range(6):
        for i in range(6-c):
            for j in range(i+1):
                d = ROOT**2-1-arm(i,j,c)-arm(j,i,c)
                assert d>0
                data[i,j,c] = (ROOT-1)**2/d
    return data


def select(w,a,ports):
    if len(ports)!=2 or any(w[u]!=1 or len(a[u])>6 for u in ports):
        raise ValueError("need two unit roots within the six cap")
    other = [v for v in a if w[v]==1 and len(a[v])>6]
    if not other:
        return None
    if len(other)>1 or any(v in a[other[0]] for v in ports):
        raise ValueError("one remote exception required")
    return other[0]


def local(w,a,ports,z,depth,*,pay=True,trace=None,multiplicity=1):
    """Give the remote site a single upper bound per residual call.

    pay=False uses the whole interval [0,multiplicity] at z.
    multiplicity > 1 requires a merged pair of unit twins.
    """
    x,y = ports
    contacts = {v for v in (a[z] if z is not None else ()) if w[v]==1}
    reserved = contacts & (a[x]|a[y])
    shared = reserved & a[x] & a[y]
    assert multiplicity in (1,2,3)
    extra = int(multiplicity>1)
    r0 = 1<<(4-extra)
    budget = tuple(-(-GRID*multiplicity*r0**k//(r0+1)**k) for k in range(10))
    calls = 0

    def rec(v,skip,h,top=False):
        nonlocal calls
        calls += 1
        if v==z:
            kept = 0
            if pay:
                for j in contacts:
                    if j not in skip and len(a[j]-skip-{z})<=4-extra:
                        kept += 1
                        if kept==9:
                            break
            if trace is not None:
                trace[kept] += 1
            return 0,budget[kept]
        if w[v]<=F(1,2):
            return 0,GRID//2
        kids = a[v]-skip
        if len(kids)>5 or w[v]!=1:
            raise ValueError("unexpected residual degree or weight")
        if not h:
            return GRID>>(len(kids)+extra*(z in kids)),GRID

        def key(j):
            if top:
                return (2 if j in shared else int(j in reserved)),j
            if j==z:
                return -1,j
            if j in reserved:
                return 2,j
            return int(j not in contacts),j

        removed = skip|{v}
        low = high = GRID
        for j in sorted(kids,key=key):
            l,u = rec(j,removed,h-1)
            low,high = low*GRID//(GRID+u),-(-high*GRID//(GRID+l))
            removed.add(j)
        return low,high

    l,u = rec(x,{y},depth,True)
    p,q = rec(y,{x},depth,True)
    return (F(GRID,GRID+u+q),F(GRID,GRID+l+p)),calls


def estimate(rec):
    base = marker_bounds(rec.triples,rec.marker)
    coin = base.coin(rec)
    if coin.error<F(1,4):
        return coin,-1,0
    if base.kind!="00" or not all(base.activity):
        raise ValueError("expected the positive both-absent marker")
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,_ = f.tables[f.at]
    z = select(w,a,ports)
    low,high = base.refined
    calls = 0
    for h in range(DEPTH+1):
        (l,u),n = local(w,a,ports,z,h)
        calls += n
        low,high = max(l,low),min(u,high)
        if high<low:
            raise ArithmeticError("incompatible bounds")
        coin = replace(base,refined=(low,high)).coin(rec)
        if coin.error<F(1,4):
            return coin,h,calls
    raise ArithmeticError("exceeded certified width")


def sample(reader,pins,obs,tap,rng):
    return estimate(ReceivedJoin(reader,pins,obs,tap))[0].draw(rng)


if __name__=="__main__":
    results = widths()
    assert len(results)==56
    config = max(results,key=results.get)
    width = results[config]
    # Every unit has <=5 children. z uses one final upward grid operation.
    visits = 2*(5**(DEPTH+1)-1)//4
    bound = width+F(12*visits,GRID)
    print("rows, maximum case, width, last visits",len(results),config,width,visits)
    print("rounded width",float(bound))
    assert bound<F(4999,10000) and bound/2+F(1,1<<23)<F(1,4)
