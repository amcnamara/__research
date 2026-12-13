"""Calibrated decoded frames, complete named outputs, thermal reraces and degree five."""
from fractions import Fraction
from functools import cache
from random import Random

import networkx as nx
import numpy as np

from check_crossing_path_prices_at_the_prism_marker import audit_table,fixture,tap
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from one_fixed_singleton_per_triangle_in_the_measured_prism import vacancy_probe,Split
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathSampler


def program(h,legs,inverted):
    rows = list(vacancy_probe(h).rows)
    j = 3*(h.n+legs[0][0][-2])
    a,b,c = rows[j]
    assert (a,c)==(tap(h,legs,inverted=True)+1,tap(h,legs)+1)
    rows[0],rows[j] = (a,c,b),rows[0]
    return Split(rows,inverted=inverted,by_color=True)


def degree_five():
    g = nx.disjoint_union(nx.wheel_graph(6),nx.cycle_graph(28))
    g.add_edge(1,6)
    h,l,_ = fixture(4,graph=g)
    eps = Fraction(1,32)
    s = PathSampler(h.triples,tap(h,l),epsilon=eps)
    assert len(s.adj)==34 and max(v.bit_count() for v in s.adj)==5
    exact = PathSampler(h.triples,tap(h,l),epsilon=None)
    assert [v.mass for v in exact.sectors]==[106875258,93962219]
    print("estimated", [float(v.mass) for v in s.sectors],s.residual.tree.stats)

    @cache
    def bounds(mask):
        if not mask:
            return Fraction(1),Fraction(1)
        i = mask & -mask
        without = bounds(mask^i)
        with_it = bounds((mask^i)&~s.adj[i.bit_length()-1])
        p = s.residual.chance(mask,i)
        return min((1-p)*without[0],p*with_it[0]),max((1-p)*without[1],p*with_it[1])

    for mask in sorted({r.free for r in s.both.rows}):
        estimate = s.residual.partition(mask)
        count = exact.residual.partition(mask)
        lo,hi = (x*estimate for x in bounds(mask))
        print("residual size, Z, min and max atom weights",mask.bit_count(),count,
              float(lo),float(hi))
        assert 1-eps/8<=lo<hi<=1+eps/8
    print("states",bounds.cache_info(),s.residual.tree.stats)
    for b in (0,1):
        s.draw(Random(4823),bit=b)
    h,l,_ = fixture(2,graph=nx.complete_graph(7))
    try:
        PathSampler(h.triples,tap(h,l))
    except ValueError as err:
        assert "degree-five" in str(err)
    else:
        raise AssertionError("missed degree cap")


class Conditional(Random):
    """Fix the order of arms and an actual proposed spin vector."""
    def __init__(self,seed,n,w,route):
        super().__init__(seed)
        self.n,self.w,self.plan = n,w,list(route)
        self.seen = []

    def randrange(self,stop,*args):
        if stop.bit_length()>self.n:
            tail = self.plan.pop(0) if self.plan else False
            self.seen.append(int(tail))
            return stop-1 if tail else 0
        return super().randrange(stop,*args)

    def getrandbits(self,k):
        if k==self.n:
            return self.w
        return super().getrandbits(k)


def read(inv):
    h,legs,_ = fixture(4)
    p = program(h,legs,inv).program
    job,reader,obs,names = carrier(p)
    r = ReceivedJoin(reader,{},obs,names)
    assert r.program==p and r.inverted==inv and r.unit==job.ground_factor
    n = r.law.N
    assert r.fiber.lift_count==1<<(29*(n-len(job.checks))-14)
    s = PathSampler(r.triples,r.marker,epsilon=None)
    # Direct asks suffix >=2, inverted asks if its successor is active.
    truth = (15,16) if inv else (21,10)
    offered = tuple(int(v.mass) for v in s.sectors)
    valid = audit_table(s)
    assert truth==tuple(sum(((r.marker in labels)^inv)==b for labels in valid)
                        for b in (0,1))
    assert offered==((19,16) if inv else (22,13))
    print("N, pairs, names, true XOR counts, envelope XOR counts",n,len(obs),names,
          truth,offered[::-1] if inv else offered,flush=True)
    assert s.dimension==2 and len(s.breaks)==2 and len(s.orbits)==1
    z = 31*r.unit*r.fiber.lift_count
    assert (r.fiber.lift_count*r.fiber.logical_count<<2000)*r.law.q.numerator<z*r.law.q.denominator
    default = p.ground(p.default)
    assert all((m&default).bit_count()%2==b for _,m,b in r.fiber.logical)
    assert r.law.energy(default)==r.law.floor
    j = next(i for i in sorted(r.fiber.singles) if default>>i&1)
    raised = default^(1<<j)
    assert r.law.energy(raised)==r.law.floor+1

    def verify(word,bit=None,delta=0):
        data = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
        vals = 1^np.unpackbits(data,bitorder="little")[:30*n]
        assert all(vals[x-1]^vals[y-1]==rhs for (x,y),rhs in obs)
        taps = tuple(int(vals[i-1]) for i in names)
        assert bit is None or taps[0]^taps[1]==bit
        parities = vals.reshape(n,30).sum(axis=1)%2
        w = int.from_bytes(np.packbits(parities,bitorder="little").tobytes(),"little")
        assert r.law.energy(w)==r.law.floor+delta
        if delta:
            assert w==raised
        return taps

    rng = Random(719)
    words = [verify(r.lift(s.draw(rng,bit=b^inv),rng),b) for b in (0,1)]
    words.append(verify(s.named(r,rng)))
    # First a rejected floor candidate then an accepted actual excess-one draw.
    seed = next(i for i in range(2000) if s.attempt(Random(i)) is None)
    force = Conditional(seed,n,raised,(False,True))
    words.append(verify(s.named(r,force),delta=1))
    assert force.seen==[0,1]
    again = Conditional(393,n,default,(True,False))
    words.append(verify(s.named(r,again)))
    assert again.seen[:2]==[1,0] and not any(again.seen[1:])
    print("inv, words, restart traces",inv,words,force.seen,again.seen,s.stats,flush=True)

    # The exact channel uses the same measured input and floor multiplicities.
    from exact_counts_from_competing_prism_path_bounds import ExactPaths
    e = ExactPaths(r.triples,r.marker)
    assert {e.unrank(j) for j in range(sum(e.counts))}==valid
    assert r.floor_counts(e.counts)==tuple(k*r.unit*r.fiber.lift_count for k in truth)
    outputs = [verify(r.lift(e.draw(rng,bit=b^inv),rng),b) for b in (0,1)]
    outputs.append(verify(e.named(r,rng)))
    down = Conditional(491,n,raised,(True,))
    outputs.append(verify(e.named(r,down),delta=1))
    up = Conditional(388,n,default,(True,False))
    outputs.append(verify(e.named(r,up)))
    assert down.seen==[1] and up.seen==[1,0]
    print("exact labels, taps, excess and restart",e.counts,outputs,down.seen,up.seen,flush=True)


if __name__=="__main__":
    degree_five()
    read(False)
    read(True)
