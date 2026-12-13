"""Exact tile, scalar, adversarial bracketing and outward-rounded full-size checks."""

from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product

import networkx as nx

from check_calibrated_seven_layer_prism_weights import integers
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import counts
from tuning_the_connected_prism_front_at_one_fixed_back_length import (
    DENSE, FRONT, LIGHT, Size, advance, append_tiles, back_mass, calibration,
    crossing_estimate, invert, rooted_graph, tile_mass, two_layers,
)


def tiles():
    for edges, expected in ((DENSE,(11,4)),(LIGHT,(24,2))):
        g = nx.Graph(edges)
        assert nx.is_connected(g) and nx.is_bipartite(g) and g.degree(0) <= 4
        words = [w for w in range(64) if all(not(w >> i & w >> j & 1) for i,j in edges)]
        assert tuple(sum(w&1==b for w in words) for b in (0,1)) == expected
        def mean(activity,blocked):
            weights = [w.bit_count() for w in words if not(blocked and w&1)]
            return sum(m*activity**m for m in weights)/sum(activity**m for m in weights)
        cold = [mean(F(1),b) for b in (False,True)]
        warm = [mean(F(3,4),b) for b in (False,True)]
        assert max(cold)-min(warm) < F(1,3)
        print("tile",expected,"means",cold,warm)
    for a,b in product(range(2),repeat=2):
        allowed = lambda w: not (w&1 and (a or b))
        def total(edges):
            return sum(allowed(w) and not any(w>>u & w>>v & 1 for u,v in edges)
                       for w in range(64))
        assert F(26,15) <= F(total(LIGHT),total(DENSE)) <= F(24,11)
    for order in [0,1,2,17,89]:
        assert integers(order)==back_mass(order)
    for copies in [6,60,600]:
        size = Size(100,copies)
        for m,extra in product(range(1,101),range(2)):
            assert FRONT+copies*(m+1+extra)+6*size.tiles(m,extra)==size.order
    for h in range(2):
        core = rooted_graph(nx.empty_graph(1),0,1,0,1,1)
        g = append_tiles(core,6,1,h)
        b = calibration(len(g),1)
        packet = two_layers(g,b,services=17,sources=22)
        assert packet.common == 27 and len(packet.checks)==102
        tiny = two_layers(g,b)
        old = two_layers(g,b,services=tiny.services,sources=tiny.sources,side=len(tiny.prism)//2)
        assert old.checks==tiny.checks and old.taps==tiny.taps and old.common==tiny.common
        for values in (dict(services=16),dict(services=17,sources=17)):
            try:
                two_layers(g,b,**values)
            except ValueError:
                pass
            else:
                raise AssertionError("short budget")
        sets = [w for w in range(1<<len(g)) if not any(w>>a & w>>b & 1 for a,b in g.edges)]
        assert len(sets)==tile_mass(1,h,(2*counts(1,1)[0],counts(1,1,True)[0]))
        assert sum(w&3 != 0 for w in sets)==tile_mass(1,h,(2*counts(1,1)[1],counts(1,1,True)[1]))


def noisy_grid():
    trials = 0
    for z,w in [(2,1),(4,3),(11,9),(15,11),(33,32),(65,64)]:
        # Use reduced markers and exact arithmetic. The oracle only needs to agree
        # beyond the 16-bit band. Responses inside can be inconsistent.
        n = z.bit_length()
        r = 120
        target = 62+r*(n+2)
        j = 73*target
        back = sum(advance((counts(5,0)[0],counts(5,0,True)[0]),j-1,(1,1)))
        estimates = []
        for k in range(2):
            t = 12*target + (1-k)*r//6
            v,u = counts(5,5)[0],counts(5,5,True)[0]
            start = advance(((z<<k)*v,w*u),r-1,(z<<k,w))
            true = sum(start)
            cache = {}
            def answer(h):
                if h not in cache:
                    cache[h] = tile_mass(t,h,start)
                value = cache[h]
                if value >= back<<16:
                    return True
                if back >= value<<16:
                    return False
                return bool(policy(h))
            assert not answer(0) and answer(t)
            values = []
            for policy in (lambda h: 0,lambda h: 1,lambda h: h%2):
                h,estimate = crossing_estimate(t,back,answer)
                assert not answer(h-1) and answer(h)
                assert (estimate<<18)>true and (true<<19)>estimate
                values.append(estimate)
                trials += 1
            estimates.append(values)
        for a,b in product(*estimates):
            _,zhat = invert(n,r,a,b)
            assert zhat>0 and (zhat+F(1,r))**r * 2**8192 >= z**r
            assert zhat**r <= z**r * 2**8192
    print("hostile integer bisections",trials)


def fan_decimal(height, blocked, odd):
    # Products of nonnegative terms only. No subtractive cancellation.
    a = b = c = D(1)
    d = D(not blocked)
    def fifth(x):
        return x*x*x*x*x
    for _ in range(height):
        h = a+b
        c,d = (c+d)*h*h*h*h,c*a*a*a*a
        a,b = fifth(h),fifth(a)
    return a*d+b*c if odd else a*c+a*d+b*c


def large(z,w,size,m,extra,t,light,odd,rounding):
    with localcontext() as c:
        c.prec,c.rounding,c.Emax,c.Emin = 72,rounding,10**14,-10**14
        x,y = D(z<<extra),D(w)
        free,taken = (fan_decimal(8,b,odd) for b in (False,True))
        state = advance((free*x,taken*y),size.copies-1,(x,y))
        state = advance(state,light,(D(24),D(2)))
        front = sum(advance(state,t-light,(D(11),D(4))))
        back = sum(advance(tuple(fan_decimal(7,b,odd) for b in (False,True)),
                           size.order-1,(D(1),D(1))))
        assert m+extra+1 <= size.population+2
        return front,back


def real_brackets():
    for z,w,n,r in [(2,1,1,6),(15,11,6,1152000)]:
        size = Size(n,r)
        for k in (0,1):
            t = size.tiles(n,k)
            def prices(h, odd=False):
                return [large(z,w,size,n,k,t,h,odd,d) for d in (ROUND_FLOOR,ROUND_CEILING)]
            def side(h):
                (a,b),(c,d) = prices(h)
                assert a<=c and b<=d
                if a>d:
                    return True
                assert c<b
                return False
            left,right = 0,t
            while right>left+1:
                h = (left+right)//2
                if side(h):
                    right = h
                else:
                    left = h
            assert not side(left) and side(right)
            def rate(h):
                (a,b),(c,d) = prices(h)
                (x,y),(u,v) = prices(h,True)
                with localcontext() as ctx:
                    ctx.prec,ctx.Emax,ctx.Emin = 50,10**14,-10**14
                    ctx.rounding = ROUND_FLOOR
                    num_lo,den_lo = x+y,a+b
                    ctx.rounding = ROUND_CEILING
                    num_hi,den_hi = u+v,c+d
                    hi = num_hi/den_lo
                    ctx.rounding = ROUND_FLOOR
                    lo = num_lo/den_hi
                    assert int(lo*10**9) == int(hi*10**9)
                    return int(lo*10**9)
            values = [rate(h) for h in (0,left,right,t)]
            assert values[-1]-values[0]>500100000
            print("registered n=j",size.order,"r",r,"extra",k,"tiles",t,
                  "first high",right,"XOR billionths",values)


if __name__=="__main__":
    tiles()
    real_brackets()
    noisy_grid()
