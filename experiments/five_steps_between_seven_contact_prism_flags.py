"""Support bounds for two odds with seven-contact sites at distance >=5.

All integer roundings in this certificate are upward. The output sampler
uses directed rounding at every step of its ordered conditional products.
"""
from dataclasses import replace
from fractions import Fraction as F

from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import active_graph
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from two_route_marker_odds_without_counting_prism_completions import marker_bounds

Q = 16
S = 1<<28
KROOT = F(223,100)
DEPTH = 18


def least(ok,cap=2*S):
    a,b = 0,cap
    if not ok(b):
        return None
    while b-a>1:
        y = (a+b)//2
        if ok(y):
            b = y
        else:
            a = y
    return b


def terminal(d,*,Q=Q):
    denom = ((1<<d)+1)**Q
    return tuple(max(S,least(lambda c:c**Q*denom >= (S**Q<<(i+d*Q))))
                 for i in range(Q+1))


def assemble(previous):
    # H is a full seven. A has one H child. B, C, D require H at distance
    # at least two, three, four, respectively, in the downward unfolding.
    rows = [[] for _ in previous]
    for h,a,b,c,d in zip(*previous,strict=True):
        for r,v in zip(rows,(d**6,h*b**4*S,max(a,b)*b**4*S,b**5*S,c**5*S),strict=True):
            r.append(v)
    return rows


def propagate(numerators,original,*,Q=Q):
    # numerator[j] / S**6 bounds u / l**(j/Q).
    powers = [v**Q for v in numerators]
    out = [S]
    for i in range(1,Q+1):
        best = original[i]
        for j in range(1,Q):
            a = i*j
            rhs = powers[j]*a**j
            def den(y):
                return Q*Q*S+(Q*Q-a)*y
            y = least(lambda y:y**(Q-j)*den(y)**j*S**(5*Q)>=rhs)
            if y is None:
                continue
            rhs = (S+y)**i*S**(Q-i)*den(y)**Q
            scale = (den(y)+a*y)**Q
            c = least(lambda c:c**Q*scale>=rhs,best)
            if c is not None:
                best = max(S,c)
        out.append(best)
    return tuple(out)


def intercept(numerators,*,root=KROOT,Q=Q):
    K = root**2
    best = F(1)
    for j in range(1,Q):
        factor = S**(5*Q+j)*(Q*K.numerator)**j
        rhs = numerators[j]**Q*(j*K.denominator)**j
        y = least(lambda y:y**(Q-j)*factor>=rhs)
        if y is not None:
            best = min(best,F((Q-j)*y,Q*S))
    return best


def widths(depth):
    first = terminal(6),*(4*[terminal(5)])
    old = first
    for i in range(depth):
        data = assemble(old)
        if i+1==depth:
            h,a,b,_,d = map(intercept,data)
            return tuple((KROOT-1)**2/(KROOT**2-1-u) for u in (h+d,2*max(a,b)))
        old = [propagate(row,cap) for row,cap in zip(data,first,strict=True)]


def separated(adj):
    """Radius-two balls around distinct sevens must be disjoint."""
    seen = set()
    for v,kids in adj.items():
        if len(kids)>7:
            return False
        if len(kids)==7:
            ball = {v}|kids|{w for u in kids for w in adj[u]}
            if seen.intersection(ball):
                return False
            seen.update(ball)
    return True


GRID = 1<<80
CERT = F(49925,100000)


def interval(w,adj,ports,depth,*,max_children=6):
    visits = 0

    def rec(v,removed,h):
        nonlocal visits
        visits += 1
        kids = sorted(adj[v]-removed)
        active = w[v]
        if len(kids)>max_children or not 0<active<=1:
            raise ValueError("invalid child count or activity")
        lo = hi = GRID
        if h:
            skip = removed|{v}
            for u in kids:
                a,b = rec(u,skip,h-1)
                lo,hi = lo*GRID//(GRID+b),-(-hi*GRID//(GRID+a))
                skip.add(u)
        else:
            lo >>= len(kids)
        p,q = active.numerator,active.denominator
        return lo*p//q,-(-hi*p//q)

    x,y = ports
    a,b = rec(x,{y},depth)
    c,d = rec(y,{x},depth)
    return (F(GRID,GRID+b+d),F(GRID,GRID+a+c)),visits


def estimate(rec):
    """One calibrated ReceivedJoin. Return the first certified dyadic coin."""
    base = marker_bounds(rec.triples,rec.marker)
    coin = base.coin(rec)
    if coin.error<F(1,4):
        return coin,-1,0
    if base.kind!="00" or not all(base.activity):
        raise ValueError("outside the supported positive marker")
    f = RotationFactors(rec.triples,rec.marker)
    w,adj = active_graph(f)
    if not separated(adj):
        raise ValueError("seven-contact flags too close or degree too high")
    ports,_ = f.tables[f.at]
    calls = 0
    lo,hi = base.refined
    for h in range(DEPTH+1):
        (a,b),n = interval(w,adj,ports,h)
        calls+=n
        lo,hi = max(a,lo),min(b,hi)
        if hi<lo:
            raise ArithmeticError("incompatible enclosures")
        coin = replace(base,refined=(lo,hi)).coin(rec)
        if coin.error<F(1,4):
            return coin,h,calls
    raise ArithmeticError("spaced graph exceeded certified error")


def sample(reader,pins,observations,tap,rng):
    rec = ReceivedJoin(reader,pins,observations,tap)
    return estimate(rec)[0].draw(rng)


if __name__=="__main__":
    a,b = widths(DEPTH)
    assert a==F(451240001536,903848211061)
    assert b==F(338430001152,692564260327)
    # Each path product has at most six rounded divisions and one final
    # attenuation. Each rounded error propagates with coefficient <=1.
    visits = 2*(6**(DEPTH+1)-1)//5
    assert max(a,b)+F(14*visits,GRID)<CERT
    assert CERT/2+F(1,1<<23)<F(1,4)
    print("widths",a,float(a),b,float(b),"visits at final depth",visits)
