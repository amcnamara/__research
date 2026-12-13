"""Count changed serial sources by raw bit projection. Replay every floor stopping interval."""

from collections import Counter
from functools import cache
from itertools import product
from fractions import Fraction as F
from random import Random

from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard
from paying_for_blue_fork_search_in_a_serial_prism import PaidForks, ActiveFiber, SignedPaths


def raw(n, clauses, seed):
    given = SixGuard.compile(n,clauses).clauses
    ids = sorted({abs(lit) for c in given for lit in c})
    rng = Random(seed)
    perm = dict(zip(ids,rng.sample(ids,len(ids))))
    data = [tuple((1 if k>0 else -1)*perm[abs(k)] for k in rng.sample(c,3)) for c in given]
    rng.shuffle(data)
    return tuple(data)



def profiles(rows, kept):
    """Exhaust projections by SAT, then count free variables after determining all forced bits."""
    import z3
    ids = {abs(x) for c in rows for x in c}
    u = {i:z3.Bool(f'x{i}') for i in ids}
    val = lambda x:u[x] if x>0 else z3.Not(u[-x])
    s=z3.Solver()
    assert all(any(x>0 for x in c) and any(x<0 for x in c) for c in rows)
    rows = rows + (tuple(ids),tuple(-x for x in ids))
    s.add(*(z3.Or(*(val(x) for x in c)) for c in rows))

    @cache
    def mass(eq, left):
        if () in eq:
            return 0
        if not eq:
            return 1<<left
        c = min(eq,key=len)
        j = c[0]
        return sum(mass(tuple(tuple(x for x in r if x!=-k) for r in eq if k not in r),
                        left-1) for k in ((j,) if len(c)==1 else (j,-j)))
    out=Counter()
    while True:
        ok=s.check()
        if ok==z3.unsat: break
        assert ok==z3.sat
        m=s.model()
        lits = {i if z3.is_true(m.eval(v,model_completion=True)) else -i for i,v in u.items()}
        part = {x for x in lits if abs(x) in kept}
        s.push()
        s.add(*map(val,part))
        forced=set()
        for j in lits:
            test=s.check(val(-j))
            assert test in (z3.unsat,z3.sat)
            if test==z3.unsat: forced.add(j)
        s.pop()
        assert part<=forced
        s.add(z3.Or(*(val(-x) for x in part)))
        eq = tuple(tuple(x for x in c if -x not in forced) for c in rows if forced.isdisjoint(c))
        out[frozenset(kept&part)] = mass(eq,len(ids)-len(forced))
        mass.cache_clear()
    return out

class Tape:
    """Each entry is a randrange size and a representative of the specified interval."""
    def __init__(self,seq):
        self.seq = iter(seq)

    def randrange(self,n):
        size,v = next(self.seq)
        assert size==n and 0<=v<n
        return v

    def getrandbits(self,k):
        return self.randrange(1<<k)

    def done(self):
        assert next(self.seq,None) is None


def expose(rule,counts,last):
    """Every stopping visit of the executable, including exhaustion."""
    q=rule.search
    D=q.advance
    keys, masks = [], []
    doubles=Counter()
    for i,pin in enumerate(q.masks()):
        for v in q.at(pin):
            assert set(v)==q.p.core
            key=frozenset(j for j in v if v[j])
            assert ActiveFiber(q.p,v).mass==counts[key]>=D
            keys.append(key)
            masks.append(i)
            doubles[sum(not any(v[j] for j in f) for f in q.p.routes[0].values()
                        if len(f)==2)] += 1
    assert set(counts)==set(keys) and len(keys)==len(counts)
    if last:
        assert masks==[q.scans-1]
    witness = None if rule.first is None else frozenset(k for k in rule.first if rule.first[k])
    credit = counts[witness] if witness is not None else D if counts else 0
    assert credit==rule.credit
    M=3+sum(counts.values())
    # Construct all stopping cylinders from independently counted masses.
    pool=3+credit
    rest=F(1,pool)
    events=[([(pool,1)],1,1-rest,0,0)]
    tape=[(pool,0)]
    for i,key in enumerate(keys):
        if key==witness:
            continue
        w=counts[key]-(D if witness is None and i==0 else 0)
        if w==0:
            continue
        pool+=w
        events.append((tape+[(pool,w-1)],1,rest*w/pool,masks[i]+1,i+1))
        tape=tape+[(pool,w)]
        rest=rest*(pool-w)/pool
    events.append((tape,0,rest,q.scans if counts else 0,len(keys)))
    assert sum(p for _,_,p,_,_ in events)==1 and rest==F(1,M)
    visited=Counter()
    orig_masks,orig_at=q.masks,q.at

    def trace_masks():
        for mask in orig_masks():
            visited[0]+=1
            yield mask

    def trace_at(pin):
        for word in orig_at(pin):
            visited[1]+=1
            yield word

    q.masks,q.at=trace_masks,trace_at
    try:
        for seq,bit,_,scans,hits in events:
            visited.clear()
            tape=Tape(seq)
            assert rule.floor_coin(tape)==bit
            tape.done()
            assert visited[0]==scans and visited[1]==hits
    finally:
        q.masks,q.at=orig_masks,orig_at
    e=sum(p*a for _,_,p,a,_ in events)
    h=sum(p*b for _,_,p,_,b in events)
    if not counts:
        assert e==h==0
    else:
        assert e<=F(q.scans,3+credit)
        if last:
            assert e==F(q.scans,3+credit)
        assert h<=F(1,3+D)+sum(F(1,3+j*D) for j in range(1,len(keys)))
    if len(counts)==9:
        assert doubles==Counter({0:4,1:4,2:1}) and masks==[4,4,4,4,5,5,6,6,7]
        assert len({counts[k] for k in keys})>1
    print("witness, masks, double zeros, first, mean scans, mean visits",
          witness is not None,masks,doubles,counts[keys[0]] if keys else 0,float(e),float(h))
    return events,e,h


def controls():
    samples=[
        (1,[(1,),(-1,)],37,0),
        (5,[(1,),(-2,),(3,),(-4,),(5,)],0,89411558400),
        (3,[(1,)],2,16139520),
        (2,[(-1,2)],41,335664),
    ]
    for n,clauses,seed,total in samples:
        rows=raw(n,clauses,seed)
        test=SignedPaths(rows)
        counts=profiles(rows,test.core)
        print("sites, active, groups",len(test.names),sum(counts.values()),len(counts))
        assert sum(counts.values())==total
        decision=PaidForks(rows,decision=bool(counts))
        events,e,h=expose(decision,counts,n==5)
        yield decision,counts,events,e,h
        if counts:
            # Witness the last discovered core, not necessarily the heaviest.
            v=list(decision.search.groups())[-1]
            given=PaidForks(rows,core=v)
            other,a,b=expose(given,counts,n==5)
            assert other[-1][2]==events[-1][2]
            assert a<=e and b<=h
            yield given,counts,other,a,b


if __name__=="__main__":
    assert len(list(controls()))==7
