"""Two fully numbered signed carriers for the same pair of routed programs."""

from hashlib import sha256
from fractions import Fraction
from random import Random

import numpy as np

from check_routed_latin_marker_from_both_sides_of_a_dense_grid import routed
from linear_positive_triples_on_a_programmable_prism import Split,linear
from packed_numbered_prism_three_cycle_inputs import PackedReader,emit,panels
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from recovering_measured_strips_of_joined_four_terminal_prism_matchings import StripShore
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from shared_color_completions_at_the_prism_marker import SharedColorTable
from weighted_order_ideals_on_measured_prism_implications import IdealShore


def controls():
    # The first block nominates different nonzero rotations. The second
    # switches to a common nomination by moving two edges in the last layer.
    starts = []
    for tied in (False,True):
        tr,_ = routed([(0,0,False),(0,0,tied)])
        starts.append(tr)
    rows = [[] for _ in range(18)]
    for i,edge in enumerate(starts[0]):
        for j,v in enumerate(edge):
            rows[6*j+v].append(i+1)
    for row in rows:
        row.sort(key=lambda e:(e-1)%9 not in (0,4,8))
    a = Split(tuple(map(tuple,rows)),inverted=True,by_color=True)
    assert linear(a.rows) and a.rows[0][0]==1
    swap = {12:16,16:12}
    last = tuple(tuple(swap.get(e,e) for e in row) for row in rows[12:])
    b = Split(a.rows[:12]+last,inverted=True,by_color=True)
    assert linear(b.rows)
    for s,tr in zip((a,b),starts,strict=True):
        assert all(tr[e-1][j]==i for j in range(3)
                   for i,row in enumerate(s.rows[6*j:6*j+6]) for e in row)
    g,h = a.program,b.program
    assert g.default==h.default and g.ground(g.default)==h.ground(h.default)
    assert sum(x!=y for x,y in zip(g.successor,h.successor,strict=True))==4
    return g,h


def both_files(decorated):
    # Force one physical sign frame for the two programs before any read.
    g,h = controls()
    seed = 51837+int(decorated)
    rows,pins,obs,tap = emit(g,decorated,seed)
    digest = sha256(memoryview(rows)).digest()
    del rows
    rows,fixed,after,other = emit(h,decorated,seed)
    assert sha256(memoryview(rows)).digest()==digest and pins==fixed and other==tap
    change = set()
    for (a,x),(b,y) in zip(obs,after,strict=True):
        if a!=b:
            assert len(set(a)&set(b))==1
            if x!=y:
                change.add(min(set(a)^set(b)))
    assert change.isdisjoint(pins) and change.isdisjoint(tap)
    if change:
        flip = np.zeros(1+int(max(int(rows.max()),-int(rows.min()))),dtype=np.bool_)
        flip[list(change)] = True
        for panel in panels(rows):
            panel[flip[np.abs(panel)]] *= -1
    def gauge(pairs):
        return tuple(((a,b),x^(a in change)^(b in change)) for (a,b),x in pairs)
    observed = tuple(map(gauge,(obs,after)))
    assert [x for _,x in observed[0]]==[x for _,x in observed[1]]
    assert sum(a!=b for a,b in zip(*observed,strict=True))==120
    print("printed, decorated, clauses, SHA256, pins, observed, probe, toggles",
          decorated,len(rows),sha256(memoryview(rows)).hexdigest(),len(pins),len(obs),tap,len(change),flush=True)
    return rows,pins,observed,tap


def repair(reader,receiver,x):
    # Specialize the aligned-lane repair to bundles with no measured name.
    native = reader.native
    data = np.unpackbits(np.frombuffer(
        x.to_bytes((len(native.sites)+7)//8,'little'),dtype=np.uint8),bitorder='little')
    sites = np.asarray([receiver.fiber.bundles[i] for i in sorted(receiver.fiber.singles)])
    signs = native.source[native.order,1:].reshape(-1)
    assert len(signs)==native.ext.size
    bias = np.bincount(native.ext.reshape(-1),weights=np.where(signs>0,1,-1))[sites]
    # In this convention a canonical zero is a true positive physical literal.
    fill = (bias<0).astype(np.uint8)
    wrong = ((data[sites]^fill).sum(axis=1)%2).astype(bool)
    fill[wrong,np.abs(bias[wrong]).argmin(axis=1)] ^= 1
    assert not ((data[sites]^fill).sum(axis=1)%2).any()
    data[sites] = fill
    return int.from_bytes(np.packbits(data,bitorder='little').tobytes(),'little')


def priors(receiver):
    h = receiver.shore
    assert h.component is None
    for cls,needle in ((StripShore,"more than two nonunary"),(IdealShore,"binary services")):
        try:
            cls(receiver.law,h.old,receiver.fiber.logical)
        except ValueError as error:
            assert needle in str(error)
        else:
            raise AssertionError("a previous reader already prices this sector")


def check(decorated):
    data,pins,observed,tap = both_files(decorated)
    reader = PackedReader(data)
    repeat = 2*reader.n+31
    P = int(reader.native.variable.sum())*(repeat-1)+len(reader.native.variable)
    for i,obs in enumerate(observed):
        receiver = ReceivedJoin(reader,pins,obs,tap)
        priors(receiver)
        assert receiver.inverted and receiver.unit==controls()[i].prism().ground_factor
        points = receiver.triples
        painter = RoutedLatin(points,receiver.marker)
        assert painter.counts()==((2,1),(0,2))[i]
        assert SharedColorTable(points,receiver.marker).counts()==painter.counts()
        base = SharedColorTable(points,receiver.marker,projected=True)
        assert base.counts()==(24,12)
        names = receiver.floor_counts(painter.counts())
        expected = (Fraction(2,3),Fraction(0))[i]
        assert Fraction(names[1],sum(names))==expected
        lo,hi = receiver.interval(painter.counts())
        assert lo<=expected<=hi and hi-lo < Fraction(1,1<<2000)
        assert reader.n==6232
        print("setting, recovered, lift bits, ground XOR, repetition, pivots",
              i,painter.counts(),receiver.fiber.lift_count.bit_length()-1,expected,repeat,P,flush=True)
        rng = Random(51333+11*i+int(decorated))
        # Force one word of each nonempty marker sector, then use a fresh exact draw.
        for bit in (0,1,None):
            if bit is not None and not painter.counts()[bit]:
                continue
            if bit is None:
                x = receiver.draw(painter.counts(),painter.draw,rng)
            else:
                x = receiver.lift(painter.draw(rng,bit=bit),rng)
            loss,bits = reader.native.complete(x)
            assert all(bits[n]==v for n,v in pins.items())
            assert all(bits[u]^bits[v]==z for (u,v),z in obs)
            outcome = int(bits[tap[0]]^bits[tap[1]])
            assert bit is None or outcome==(bit^1)
            a,b = reader.native.prices(bits,repeat)
            assert a==loss
            print("selected, actual XOR, one layer, registered, passes",
                  bit,outcome,a,b,16*b<45*P,flush=True)
            changed = repair(reader,receiver,x)
            value,new = reader.native.complete(changed)
            c,d = reader.native.prices(new,repeat)
            assert value==c and 16*d<45*P
            assert all(new[n]==v for n,v in pins.items())
            assert all(new[u]==bits[u] and new[v]==bits[v] for (u,v),z in obs)
            assert all(new[j]==bits[j] for j in tap)
            print("independent single-bundle repair, one layer, registered",c,d,flush=True)


if __name__=="__main__":
    import sys
    for style in sys.argv[1:] or ("0","1"):
        check(bool(int(style)))
