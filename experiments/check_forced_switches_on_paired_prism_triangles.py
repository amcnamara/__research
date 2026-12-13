"""Verify a conditional replacement in the triangle and general labelled inputs."""
from collections import Counter
from itertools import product
from random import Random

import numpy as np

from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from check_named_exteriors_at_a_prism_switch import instance,selections
from check_receiving_colored_prism_joins_from_numbered_measurements import controls
from exact_counts_from_competing_prism_path_bounds import ExactPaths
from one_open_triangle_at_the_degree_six_prism_marker import CycleContacts,Split,vacancy_probe
from one_fixed_singleton_per_triangle_in_the_measured_prism import EffectiveGraph
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from switching_a_forced_matching_in_the_three_color_prism_marker import (
    ExactOne,ForcedSwitch,NoSwitch,either_arm)

SIGMA = (5,4,6,1,7,8,2,3,0)


def cycle(n):
    s = [9*i+x for i in range(n) for x in SIGMA]
    for i in range(n):
        s[9*i+5] = 9*((i+1)%n)+8
    return CycleContacts.triangle_system(s)


def mask(x):
    return {i for i in range(9) if x>>i&1}


def transfer():
    h = cycle(1)
    yes,no = {},{}
    for a,b in product(range(2),repeat=2):
        yes[a,b],no[a,b] = [],[]
        for row in product(range(4),repeat=3):
            x = {3*i+j for i,j in enumerate(row) if j<3}
            if (5 in x)!=b or a and x.isdisjoint((6,7)):
                continue
            if any(i!=5 and x.isdisjoint(h.pairs[h.sigma[i]]) for i in x):
                continue
            (yes if 4 in x else no)[a,b].append(sum(1<<v for v in x))
        assert all((w^24) in no[a,b] for w in yes[a,b])
    assert list(map(len,yes.values()))==[2,0,1,0]
    assert list(map(len,no.values()))==[5,8,1,4]
    combined = yes[0,0]+yes[1,1]
    assert set(combined)=={81,276}
    assert set.intersection(*map(mask,combined))=={4}
    choices = no[0,0]+no[1,1]
    assert [w-16 in choices for w in combined]==[False,True]
    assert {frozenset(mask(x)) for x in choices+combined}==set(h.direct())
    return combined


def ring():
    w = transfer()
    for n in (1,2,5,16):
        h = cycle(n)
        mark = 9*(h.n+4)+2
        try:
            EffectiveGraph(h.triples,mark)
        except ValueError as e:
            assert "self-opposite" in str(e)
        else:
            raise AssertionError("the one-fixed reader accepted a broken triangle")
        s = ForcedSwitch(h.triples,mark,budget=0)
        assert len(s.old)==21 and s.stats['unit']==9
        assert len(s.switches)==1 and len(s.switches[0]-s.old)==21
        if n<=2:
            for rounds in (0,1):
                try:
                    ForcedSwitch(h.triples,mark,rounds=rounds)
                except NoSwitch:
                    pass
                else:
                    raise AssertionError("early exit")
            exact = ExactPaths(h.triples,mark)
            assert len(exact.breaks)==3*n
            assert exact.counts==((9,2) if n==1 else (75,22)),exact.counts
        for t in w:
            assert s.transport(h.selection(mask(t)))==h.selection(mask(t^24))
        if n==2:
            # Retain only the complete rows internal to the first region.
            core = {9*(t+i)+j for i in (0,h.n) for t in range(9) for j in range(9)}
            rows = [r for r in s.rows if core.issuperset(r)]
            assert len(rows)==160
            force = ExactOne(len(h.triples),rows)
            for r,target in enumerate((9,15,21)):
                local = force.forced(mark,r,Counter(),True)
                assert len(local)==target
            assert local==s.old
            f = s.switches[0]
            assert len([r for r in rows if local.intersection(r)])==63
            assert all(len(local.intersection(r))==len(f.intersection(r)) for r in rows)
        print("ring,triples,depth,forced",n,len(h.triples),s.stats,flush=True)


def check(triples,m,stats):
    words = set(selections(triples))
    assert frozenset(range(0,len(triples),3)) in words
    for arm in (False,True):
        try:
            sw = ForcedSwitch(triples,m,arm=arm)
        except NoSwitch:
            stats['pass over']+=1
            continue
        source = [w for w in words if (m in w)==arm]
        if sw.old is None:
            assert not source
        images = [sw.transport(w,i) for w in source for i in range(len(sw.switches))]
        assert len(images)==len(set(images))
        assert all(v in words and (m in v)!=arm for v in images)
        l,u = sw.interval(range(0,len(triples),3))
        assert l*len(words)<=sum(m in w for w in words)<=u*len(words)
        assert 2*(u-l)<1
        stats[len(sw.switches)]+=1


def random_tables():
    stats = Counter()
    g = Random(24509)
    for n in (3,4,5):
        for _ in range(160):
            cols = [[i//3 for i in range(3*n)]]
            for k in (1,2):
                x,y = list(range(n)),list(range(n))*2
                g.shuffle(x)
                g.shuffle(y)
                cols.append([a for j in range(n) for a in (x[j],y[2*j],y[2*j+1])])
            check(tuple(zip(*cols)),g.randrange(3*n),stats)
    print("independent legal tables",stats,flush=True)
    for n,p in enumerate(controls()):
        v = p.successor
        r = len(v)//3
        rows = tuple((i//3,(v[i]-r)//3,(v[v[i]]-2*r)//3) for i in range(r))
        s = either_arm(rows,1)
        sols = list(selections(rows))
        assert (len(sols),sum(1 in w for w in sols))==((3,2) if not n else (1,0))
        if n:
            assert s.old is None
        else:
            assert not s.arm and len(s.switches)==2
            assert set(s.switches)=={w for w in sols if 1 in w}
        print("prior",n,s.stats,s.interval(range(0,r,3)))
    p,t = instance(True)
    try:
        ForcedSwitch(t,0,budget=0)
    except NoSwitch:
        pass
    else:
        raise AssertionError("missed the first branch")


def measured():
    h = cycle(1)
    rows = list(vacancy_probe(h).rows)
    m = 9*(h.n+4)
    j = rows.index((m+1,m+2,m+3))
    rows[0],rows[j] = (m+1,m+3,m+2),rows[0]
    p = Split(rows,by_color=True).program
    job,reader,obs,tap = carrier(p)
    rec = ReceivedJoin(reader,{},obs,tap)
    assert rec.program==p and not rec.inverted and rec.unit==job.ground_factor
    s = either_arm(rec.triples,rec.marker)
    exact = ExactPaths(rec.triples,rec.marker)
    assert exact.counts==(9,2) and len(s.old)==21 and len(s.switches)==1
    k = rec.unit*rec.fiber.lift_count
    assert rec.floor_counts(exact.counts)==(9*k,2*k)
    rng = Random(441)
    coin = s.coin(rec)
    assert abs(11*coin.probability()-2)<11*coin.error and 4*coin.error<1
    n = rec.law.N
    recovered = {a-1:i for i,a in enumerate(sum(rows[:len(h.triples)//3],()))}
    print("measured",n,len(obs),tap,exact.counts,s.stats,flush=True)
    for t in (81,276):
        w = {recovered[i] for i in h.selection(mask(t))}
        q = s.transport(w)
        assert q=={recovered[i] for i in h.selection(mask(t^24))}
        for bit,selected in enumerate((q,w)):
            named = rec.lift(selected,rng)
            buf = np.frombuffer(named.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            bits = 1^np.unpackbits(buf,bitorder="little")[:30*n]
            assert all(bits[a-1]^bits[b-1]==v for (a,b),v in obs)
            assert bits[tap[0]-1]^bits[tap[1]-1]==bit
            spin = int.from_bytes(np.packbits(bits.reshape(n,30).sum(1)%2,
                                              bitorder="little").tobytes(),"little")
            assert rec.law.energy(spin)==rec.law.floor
            print("mask,bit",t,bit,flush=True)


if __name__=="__main__":
    ring()
    random_tables()
    measured()
