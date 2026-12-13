"""Test local query dependence, global closure and the sharp stopping cost."""

from fractions import Fraction as F
from itertools import product

from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import calibration, marker
from individually_addressed_seams_in_the_two_lane_prism import Wiring
from local_ball_counts_on_calibrated_prism_attachments import (
    anchored, cylinder, integers, odd_back, odd_mass, traces,
)


def layout(length,width):
    c,root = cylinder(length,width,False)
    g,v = marker(1,1)
    index = {u:len(g)+i for i,u in enumerate(c)}
    g.add_nodes_from(index.values())
    g.add_edges_from((index[x],index[y]) for x,y in c.edges)
    g.add_edge(v,index[root])
    changes = []
    for i in range(length):
        moves = []
        for j,s in product(range(width),range(2)):
            moves.append(tuple((index[i,j,b,s,1],index[(i+1)%length,j,b,1-s,2])
                               for b in range(2)))
        changes.append(moves)
    return Wiring(g,calibration(8,1),changes),g,index


def validate(length,width):
    # Recover every labelled edge from the assigned token IDs, preserving sign corrections.
    wiring,g,index = layout(length,width)
    start = 2*wiring.base.sources-len(g)
    records = list(g.edges)
    stop = start+2*len(records)
    tokens = {}
    for u,(token,service,correction) in zip((v for pair in records for v in pair),
                                             wiring.base.checks[start:stop],strict=True):
        assert token not in tokens
        tokens[token] = (u,correction)
    def projection(bits):
        ans = wiring.packet(bits)
        assert ans.checks[:start]==wiring.base.checks[:start]
        assert ans.checks[stop:]==wiring.base.checks[stop:]
        active = []
        for i,(token,service,correction) in enumerate(ans.checks[start:stop],start):
            assert service==wiring.base.checks[i][1]
            u,c = tokens[token]
            assert c==correction
            active.append(u)
        assert len(active)==2*len(records)
        return {tuple(sorted(p)) for p in zip(active[::2],active[1::2],strict=True)}
    closures = [projection([0]*(length-1)+[b]) for b in (0,1)]
    assert closures[0]!=closures[1]
    for bits in product(range(2),repeat=length):
        swaps = [sum(bits[:i])%2 for i in range(length)]
        perm = {u:u for u in g}
        for (i,j,b,s,t),v in index.items():
            perm[v] = index[i,j,b^swaps[i],s,t]
        edges = {tuple(sorted((perm[x],perm[y]))) for x,y in projection(bits)}
        assert edges==closures[sum(bits)%2]
        moved = sum(a!=b for a,b in zip(wiring.base.checks,wiring.packet(bits).checks,strict=True))
        assert moved==4*width*sum(bits)
    return 2**length


def exact_pairs():
    # Phase kickback on two chosen addresses. A fixed reference supplies the odd last bit.
    counts = 0
    for length in range(1,13):
        for bits in product(range(2),repeat=length):
            values = bits + (0,)*(length%2)
            replies = []
            for j in range(0,length,2):
                a,b = 1-2*values[j],1-2*values[j+1]
                assert {(a+b)**2,(a-b)**2}=={0,4}
                replies.append((a-b)**2//4)
            assert len(replies)==(length+1)//2 and sum(replies)%2==sum(bits)%2
            counts += len(replies)
    return counts


def stop(high,low,tau):
    # A rare exact parity measurement and a mostly shared answer. No approximations.
    margin = high-low-F(1,2)
    expensive = margin+2*tau
    same = low+F(1,4)-tau
    assert 0 < expensive < 1 and 0 <= same <= 1-expensive
    q = same/(1-expensive)
    for known,p in [(0,low),(1,high)]:
        for delta in (-tau,tau):
            true = p+delta
            actual = q*(1-expensive)+expensive*known
            assert abs(actual-true)<=F(1,4)
    assert 0 < margin-2*tau <= expensive
    return margin-2*tau,expensive


def mixed():
    n = 0
    for a,b in product(range(3,40),range(1,21)):
        for tau in [F(0), F(1,65536)]:
            stop(F(60253+a,100000),F(10232-b,100000),tau)
            n+=1
    # Four independent switches on all 16384 copies of the concrete narrow cylinders.
    # Avoid constructing gigantic common denominators by enclosing their difference.
    r,j = 16384,2027761
    back = integers(j)
    odd = odd_back(j)
    unit = 10**12
    bounds = [(odd_mass(r,x,y,8)+odd)*unit//(anchored(r,x,y)+back)
              for x,y in traces(4)]
    lo = F(bounds[0]-bounds[1]-1,unit)-F(1,2)-F(2,1<<217)
    hi = F(bounds[0]-bounds[1]+1,unit)-F(1,2)+F(2,1<<217)
    assert F(20938,10**8)<lo<hi<F(20940,10**8)
    print("enclosures and cost fraction",bounds,float(lo),float(hi))
    return n


if __name__=="__main__":
    print("actual labelled closures",sum(validate(l,w) for l in [4,6,8] for w in [1,2]))
    print("coherent pair calls",exact_pairs())
    print("rare-parity lotteries",mixed())
