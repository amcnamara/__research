"""Compare the odds intervals to exact edges and the original cold numbered inputs."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from sys import argv

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_routed_latin_marker_from_both_sides_of_a_dense_grid import routed,priors
from linear_positive_triples_on_a_programmable_prism import Split
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit_series,repair
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors,RoutedLatin
from shared_color_completions_at_the_prism_marker import SharedColorTable
from two_route_marker_odds_without_counting_prism_completions import (
    marker_bounds,estimate,signed_coin)


def issue(triples,mark,default):
    """An honest default selects the marked edge iff XOR is inverted."""
    q = len(triples)//3
    rows = [[] for _ in range(3*q)]
    for j,tr in enumerate(triples):
        for i,x in enumerate(tr):
            rows[i*q+x].append(j)
    for r in rows:
        assert len(r)==3 and len(default.intersection(r))==1
        r.sort(key=lambda e:(e not in default,e!=mark))
    f = triples[mark][0]
    rows[0],rows[f] = rows[f],rows[0]
    inverted = mark in default
    assert rows[0][0 if inverted else 1]==mark
    ordered = tuple(tuple(1+e for e in row) for row in rows)
    split = Split(ordered,inverted,by_color=True)
    g = split.program
    assert split.decode(g.default) == sum(1<<j for j in default)
    return g


def two_blocks():
    rng = Random(197)
    out = []
    census = Counter()
    for a,b in product((False,True),repeat=2):
        t,_ = routed([(0,0,a),(0,0,b)])
        for j in range(9):
            table = SharedColorTable(t,j)
            z = table.counts()
            assert z == RoutedLatin(t,j).counts()
            for sign in range(2):
                census[a,b,z,bool(z[sign])] += 1
                if z[sign]:
                    g = issue(t,j,set(table.draw(rng,bit=sign)))
                    assert g.inverted==sign
                    out.append((g,z,marker_bounds(t,j).kind))
    assert len(out)==60 and sum(census.values())==72
    print("taps, supported defaults",sorted(census.items()),len(out),flush=True)
    return out


def complete(reader,rec,pins,pairs,tap,table,z,rng):
    n = reader.n
    repeat = 2*n+31
    pivots = (7*repeat+6)*n//2
    out = []
    for bit in (0,1):
        if not z[bit]:
            continue
        w = rec.lift(table.draw(rng,bit=bit),rng)
        results = []
        for named in (w,repair(reader,rec,w)):
            cost,word = reader.native.complete(named)
            assert all(word[x]==b for x,b in pins.items())
            assert all(word[x]^word[y]==b for (x,y),b in pairs)
            pair = tuple(map(int,word[list(tap)]))
            assert pair[0]^pair[1]==bit^rec.inverted
            base,price = reader.native.prices(word,repeat)
            assert cost==base
            results.append((pair,base,price))
        assert results[0][0]==results[1][0] and 16*results[1][2]<45*pivots
        out.append(results)
    print("two sectors, named then repaired, threshold",out,45*pivots,"/16",flush=True)


def numbered(items,decorated):
    rows,pins,series = emit_series((g for g,_,_ in items),decorated,440651)
    reader = PackedReader(rows)
    print("layout, signed clauses, frame",decorated,len(rows),len(pins),flush=True)
    rng = Random(15126)
    seen = Counter()
    for (g,z,kind),(pairs,tap) in zip(items,series,strict=True):
        # No program, hidden ids, flag contacts or counts in this call.
        rec = ReceivedJoin(reader,pins,pairs,tap)
        bounds,coin = estimate(rec)
        assert rec.program==g and rec.inverted==g.inverted
        assert bounds.kind==kind and rec.marker==1-g.inverted
        table = SharedColorTable(rec.triples,rec.marker)
        assert z==table.counts()
        lo,hi = rec.interval(z)
        p = F(z[1-g.inverted],sum(z))
        assert lo<=p<=hi and (hi-lo)*(1<<2000)<1
        assert max(abs(coin.probability()-p0) for p0 in (lo,hi))<=coin.error<F(1,4)
        assert all(set(coin.draw(rng))<={0,1} for _ in range(8))
        if (kind,rec.inverted)==("merged0",int(decorated)) and z==(3,2) and (kind,z,rec.inverted) not in seen:
            complete(reader,rec,pins,pairs,tap,table,z,rng)
        seen[kind,z,rec.inverted]+=1
    assert sum(seen.values())==60
    print("N, pairs, named classifications",reader.n,len(pairs),sorted(seen.items()),flush=True)


def flags(cells):
    """Color at the nominated position becomes the next retained color on its route."""
    arcs = {}
    for i,users in enumerate(cells):
        assert len(users)<=2 and len(users)==len(set(users))
        for place,flag in enumerate(users,1):
            arcs.setdefault(flag,[]).append((i,place))
    out = [(3*i+a,3*i+b,3*i+(a+b)%3)
           for i in range(len(cells)) for a,b in product(range(3),repeat=2)]
    for circuit in arcs.values():
        assert len(circuit)>=2
        for (i,r),(j,s) in zip(circuit,circuit[1:]+circuit[:1],strict=True):
            out[9*i+r] = (3*i,3*i+r,3*j+s)
    return tuple(out)


def joint(d,*,extras=0,discount=False):
    cells = [(0,1)]
    cells += [(i,j) for i in range(2) for j in range(2,d+2)]
    cells += [(j,h) for j in range(2,d+2) for h in range(d+2,d+2+extras)]
    if discount:
        cells += [(2,)]*2
    return flags(cells)


def ratios():
    for d in range(1,15):
        t = F(1,2**d)
        for sign in (False,True):
            cells = [(0,1)]*2+[(int(sign),j) for j in range(2,d+2)]*2
            tr = flags(cells)
            z = RoutedLatin(tr,1).counts()
            p = F(z[1],sum(z))
            b = marker_bounds(tr,1)
            assert b.kind=="one" and b.coarse[int(sign)]==p
            assert p==(1 if sign else t)/(2+t)
        z = RoutedLatin(joint(d),0).counts()
        assert F(z[1],sum(z))==1/(1+2*t)
        assert marker_bounds(joint(d),0).coarse == (F(1,3),1/(1+2*t))
        assert (1/(1+2*t)-F(1,3)<=F(1,2))==(d<=3)

    # A half-activity endpoint, then an active neighbor of each side.
    tr = flags([(0,1),(0,),(0,2),(1,2)])
    assert marker_bounds(tr,0).coarse==(F(2,5),F(4,7))
    z = RoutedLatin(tr,0).counts()
    assert F(z[1],sum(z))==F(4,7)

    for d,h,discount in [(3,0,False),(4,0,False),(4,0,True),(4,6,False)]:
        tr = joint(d,extras=h,discount=discount)
        b = marker_bounds(tr,0)
        rule = RoutedLatin(tr,0)
        z = rule.counts()
        p = F(z[1],sum(z))
        expect = F(5,6) if discount else F(2**d+2**h-1,2**d+3*2**h-1)
        assert p==expect
        if discount:
            assert b.coarse==(F(1,3),F(5,6)) and b.refined[0]>F(1,3)
        if h:
            assert F(8,9)-p>F(1,2) and b.refined[1]-b.refined[0]>F(1,2)
        print("additional neighbors, extras, discounted, mass, coarse, refined",
              d,h,discount,z,b.coarse,b.refined,flush=True)
        for sign in (False,True):
            default = set(rule.draw(Random(1912),bit=sign))
            g = issue(tr,0,default)
            # Predecoded bundles still recover all signed links, including the tap.
            job,reader,obs,tap = carrier(g)
            rec = ReceivedJoin(reader,{},obs,tap)
            assert rec.inverted==sign and rec.unit==job.ground_factor
            bb,coin = estimate(rec)
            assert (b.kind,b.coarse,b.refined)==(bb.kind,bb.coarse,bb.refined)
            assert RoutedLatin(rec.triples,rec.marker).counts()==z
            floor = rec.floor_counts(z)
            assert floor[1]*sum(z)==sum(floor)*z[1-sign]
            assert rec.law.q.numerator << (rec.law.N+coin.bits) < rec.law.q.denominator
            assert abs(coin.probability()-F(z[1-sign],sum(z)))+F(1,1<<coin.bits)<=coin.error<F(1,3)
            assert (coin.error<F(1,4))==(not h)


    # The marked contacts, marker weight, sign, total size and labelled
    # open neighbors agree. Full measurement routing can still distinguish.
    t = flags([(0,1)]+[(i,j) for i in range(2) for j in range(2,6)]+[(0,1)]*24)
    u = joint(4,extras=6)
    defaults = set(9*i+4*j for i in range(33) for j in range(3))
    g,h = (issue(w,0,defaults) for w in (t,u))
    assert g.inverted and h.inverted and g.default==h.default and g.m==h.m==297
    assert marker_bounds(t,0).coarse==marker_bounds(u,0).coarse
    assert RoutedLatin(t,0).counts()==(2,16) and RoutedLatin(u,0).counts()==(128,79)
    assert F(128,207)-F(2,18)==F(35,69)>F(1,2)


def census():
    rng = Random(21024)
    n = 0
    for s in range(6):
        if s==0:
            tr = flags([()])
        elif s==1:
            tr = flags([(1,)]*2)
        else:
            tr = routed([(0,0,i==0) for i in range(s)])[0]
        for j in range(len(tr)):
            check(tr,j)
            n+=1
    for _ in range(150):
        m = rng.randrange(3,8)
        cells = [(j,(j+1)%m) for j in range(m)]
        for i in range(rng.randrange(10)):
            cells.append(tuple(rng.sample(range(m),rng.choice([1,2]))))
        tr = flags(cells)
        for j in rng.sample(range(len(tr)),4):
            check(tr,j)
            n+=1
    print("literal marked instances vs shared-color table",n,flush=True)


def check(tr,j):
    z = SharedColorTable(tr,j).counts()
    p = F(z[1],sum(z))
    b = marker_bounds(tr,j)
    lo,hi = b.refined
    l,h = b.coarse
    assert l<=lo<=p<=hi<=h
    for sign in (False,True):
        # Small rational stand-in strictly inside the required temperature range.
        coin = signed_coin(b,sign,100,F(1,1<<900))
        assert abs(coin.probability()-(1-p if sign else p))<coin.error<F(1,3)
        if h-l<=F(1,2):
            assert coin.error<F(1,4)
        if l!=h:
            assert coin.error<(h-l)/2


def crown(g):
    # A crown on g+g vertices with an extra edge on its left side.
    cells = [(0,1)]+[(0,i+g+1) for i in [1,2,3]]+[(1,i+1) for i in [1,2,3]]
    cells += [(i+1,g+1+j) for i in range(1,g+1) for j in range(1,g+1) if i!=j]
    cells += [(5,6)]
    return flags(cells)


def growing():
    for g in (5,8,12):
        tr = crown(g)
        b = marker_bounds(tr,0)
        assert b.degree==(3,3) and b.coarse==(F(1,3),F(4,5))
        a = (1<<g)+3*(1<<(g-2))-1+g
        x = (1<<(g-3))+3*(1<<(g-2))-1+g-3
        y = (1<<g)+3*(1<<(g-5))-1+g-3
        p = F(a,a+x+y)
        # Independent signed-flag census, including both values of the marker.
        if g<=8:
            f = RotationFactors(tr,0)
            assert set(f.weights.values())=={(1,1)}
            edge = [1<<i|1<<j for i,j in f.edges]
            c = Counter(bool(mask&edge[0]) for mask in range(1<<len(f.weights))
                        if all(mask&e!=e for e in edge))
            assert (c[False],c[True])==(a,x+y)
        assert b.refined[0]<=p<=b.refined[1]
        try:
            RoutedLatin(tr,0)
        except ValueError as exc:
            assert "no pendant or twin" in str(exc)
        else:
            raise AssertionError("the old graph reduction already suffices")
        ranks,status,local = priors(tr,0)
        assert status=="rank cap" and local=="nonaffine or over cap"
        print("crown, cells, p, ranks, previous readers",g,b.cells,p,ranks,status,local,flush=True)


if __name__=="__main__":
    census()
    ratios()
    growing()
    items = two_blocks()
    if "--physical" in argv:
        for decorated in (False,True):
            numbered(items,decorated)
