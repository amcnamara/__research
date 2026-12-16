"""Reset by constants and literal aliases, using only the proper clauses.

One step can erase a whole connected set even when no constant reset
starts. The checked replacement is also the unique value on solutions
satisfying its pin list. This latter implication matters for the cut.
"""
from collections import defaultdict
from itertools import product
from random import Random

from a_common_parity_for_public_clause_resets import Indexed, prepare
from adding_binary_indicators_before_choosing_the_public_bit import row
from forced_public_choices_in_two_activation_halves import ternary
from testing_unequal_private_dimensions_on_two_signed_words import Guarded, B


def lift(index, pins):
    """Find signed identifications from complementary reduced binaries."""
    fixed = index.closure(pins)
    if not fixed:
        return
    adj = defaultdict(list)
    extra = set()
    for t in fixed:
        for c in index.at[-t]:
            if len(c) == 3 and fixed.isdisjoint(c):
                a,b = (v for v in c if v!=-t)
                # Unit propagation is finished, so both are free.
                assert -a not in fixed and -b not in fixed
                extra.add((a,b))
    for a,b in extra:
        if (-a,-b) in index.clauses or (-a,-b) in extra:
            adj[abs(a)].append((abs(b), (a>0)==(b>0)))
            adj[abs(b)].append((abs(a), (a>0)==(b>0)))
    def count(j):
        return len(index.at[j])+len(index.at[-j])
    targets=set()
    replace={}
    for seed in sorted(adj):
        if seed not in adj:
            continue
        chunk = {seed:False}
        todo = [seed]
        while todo:
            i=todo.pop()
            for j,flip in adj.pop(i):
                val = chunk[i]^flip
                if j not in chunk:
                    chunk[j]=val
                    todo.append(j)
                if val != chunk[j]:
                    return
        top=max(chunk,key=lambda t:(count(t),-t))
        targets.add(top)
        for i,sign in chunk.items():
            if i!=top:
                replace[i] = -top if sign!=chunk[top] else top
    domain = set(map(abs,fixed)) | set(replace)
    assert domain.isdisjoint(targets)
    def image(t):
        a = replace.get(abs(t),abs(t))
        return a if t>0 else -a
    for j in domain:
        for t in (j,-j):
            for c in index.at[t]:
                if not fixed.isdisjoint(c):
                    continue
                r = {image(v) for v in c if -v not in fixed}
                if all(-v not in r for v in r):
                    return
    return fixed,replace,domain,targets


def batch(plan, audit=None):
    """Propose frequent pairs, certify, then keep disjoint parallel moves.

    No deleted position is another move's target. A row touched by two
    accepted moves must be a tautology under either move separately.
    """
    index=Indexed(plan.clauses)
    gone=set()
    kept=set()
    props=accepted=assigned=0
    lengths=[]
    def binary_hits(pins):
        return sum(len(c)==2 for v in pins for s in (v,-v) for c in index.at[s])
    for pins in sorted(index.frequent(32), key=binary_hits, reverse=True):
        props+=1
        if any(abs(pin) in gone for pin in pins):
            continue
        move=lift(index,pins)
        if not move:
            continue
        fixed,aliases,domain,targets=move
        if not gone.isdisjoint(targets) or not domain.isdisjoint(gone|kept):
            continue
        if audit:
            # Recording only. The receiver uses no word or layout.
            audit(fixed,aliases)
        # The parallel move has one joint certificate per component,
        # computed on the original rows.
        accepted+=1
        lengths.append((len(fixed),len(aliases)))
        assigned+=len(fixed)
        gone.update(domain)
        kept.update(targets)
        plan.steps.append((pins,domain))
        for part,v in zip(plan.groups,pins):
            part.add(abs(v))
    plan.clauses={c for c in plan.clauses if gone.isdisjoint(map(abs,c))}
    plan.live-=gone
    plan.removed|=gone
    return props,accepted,assigned,sorted(lengths)


def printer(base):
    """For v outside the three old bits, add a copy of each signed literal
    OR v. Repeat the guard implications on these copies so the new names
    have uses outside their defining clauses.
    """
    N=base.n+(base.n-3)*6
    def name(v,j):
        return base.n+6*(v-4)+j+1
    def rows():
        yield from base.rows()
        for v in range(4,base.n+1):
            for j,a in enumerate((1,-1,2,-2,3,-3)):
                y=name(v,j)
                yield from ternary((-v,y),N)
                yield from ternary((-a,y),N)
                yield (v,a,-y)
        for group in base.labels:
            for guards,free in zip(base.pairs[group],base.slots[group]):
                for j in range(6):
                    for g in guards:
                        for v in range(g+1,g+B):
                            yield from ternary((-name(v,j),name(g,j)),N)
                    for v in free:
                        yield (-name(v,j),*(name(g,j) for g in guards))
    return N,rows(),name


def physical(base,seed):
    n,stream,name=printer(base)
    rng=Random(seed)
    order=list(range(1,n+1))
    rng.shuffle(order)
    col=[0]+[j if rng.randrange(2) else -j for j in order]
    # The two reference solutions are used for scoring only.
    bits=[0]*(n+1)
    for v in range(1,4):
        bits[v]=2
    for v in range(4,base.n+1):
        for j in range(6):
            bits[name(v,j)]=1 if j%2 else 2
    labels=[0]*(n+1)
    for j,v in enumerate(col):
        labels[abs(v)]=bits[j]^(3 if v<0 else 0)
    def image(v):
        return col[v] if v>0 else -col[-v]
    def truths(v):
        return labels[abs(v)]^(3 if v<0 else 0)
    raw=0
    def rows():
        nonlocal raw
        for c in stream:
            a,b,d=map(image,c)
            assert len(set(map(abs,(a,b,d))))==3
            assert truths(a)|truths(b)|truths(d)==3
            raw+=1
            yield (b,d,a) if raw%2 else (a,d,b)
    p=prepare(n,rows())
    size=len(p.clauses)
    # Test all original shortened gates survived the common preprocessing.
    def has(c):
        return row(map(image,c)) in p.clauses
    for v in range(4,base.n+1):
        for j,a in enumerate((1,-1,2,-2,3,-3)):
            y=name(v,j)
            assert has((-v,y)) and has((-a,y)) and has((v,a,-y))
    # The gate support includes every fresh name and crosses all inputs.
    def audit(fixed,aliases):
        assert all(truths(v)==3 for v in fixed)
        assert all(truths(v)==truths(t) for v,t in aliases.items())
    before=batch(p,audit)
    print("layout",n,raw,size, "proposals/accepted/constants",before[:3],
          "left",len(p.live),len(p.clauses),flush=True)
    assert p.live==set(map(abs,col[1:4]))
    assert before[1]==base.s*base.r and before[2]==base.n-3
    assert all(a*6==b for a,b in before[-1])
    assert len(p.clauses)==6
    p.finish()
    assert not p.live and len(p.steps)==before[1]+1
    # The deleted copies differ before the merger. Independently random
    # coefficients on them would destroy the signal in the last pin.
    changed=sum(z in (1,2) for z in labels)
    fired=[]
    for pins,domain in p.steps:
        fired.append(sum((labels[abs(v)] in (1,2))<<i for i,v in enumerate(pins)))
    assert fired==[0]*before[1]+[1]
    score=0
    d={i for i,z in enumerate(labels) if z in (1,2)}
    toggle=1<<sorted(p.removed).index(min(d))
    for lane,extra in product(range(4),(0,toggle)):
        tape=iter((lane,0,extra))
        score+=len(d & p.choose(lambda k: next(tape)))%2
    assert score==5
    print("changes",changed,"pins",fired[-1], "earlier",sum(fired[:-1]), "hits",score,flush=True)


def derivative():
    # Take the OR-gate derivative in a fixed direction. Both input
    # coordinates may vary affinely on the four activation patterns.
    def gate(x):
        return int(x!=0)
    tests=0
    for x,l,r,e in product(range(4),repeat=4):
        delta = lambda t:gate(t)^gate(t^e)
        assert delta(x) == delta(x^l)^delta(x^r)^delta(x^l^r)
        tests+=1
    print("affine derivatives",tests)


if __name__=="__main__":
    derivative()
    physical(Guarded(1,[58*(12+i) for i in range(1,13)]),127901)
