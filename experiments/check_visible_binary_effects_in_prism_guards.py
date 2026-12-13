"""Fewer external OR patterns than assignments, with all conditional witnesses."""
from collections import Counter
from itertools import product
from types import SimpleNamespace

from branching_on_visible_binary_effects_in_prism_guards import (
    EffectExtension, EffectPair, effects, offer, split_rows)
from check_few_assignments_of_a_binary_prism_component import (
    BinaryExtension, BinaryPair, branch_measure, budget, cell,
    clean, closure, excess, forward, propagated_cost,
    scramble, settings, specimen, truth)


def tiny(negative):
    n,rows,_,_ = specimen(1,negative,True)
    assert n==35
    return n+2,rows+((-36,-28),(-37,-29))+tuple(
        (36,37,x+9*j) for x in (1,2,3,7,8) for j in range(3))


def tiny_count(rows):
    # Both switches are forced off by cells zero and one. The other three
    # directed cycles then copy one cell bit each. Count the actual fibers.
    table = truth(9,cell(),0)
    check = [c for c in rows if len(c)==3 and abs(c[0]) in (28,29,36)
             and max(map(abs,c[1:]))<=37 and not any(30<=abs(x)<=35 for x in c)]
    assert len(check)==24
    stats = Counter()
    for w in table:
        for t in table:
            for v in table:
                x = w | t<<9 | v<<18
                if all(any(x>>(abs(a)-1)&1==(a>0) for a in c) for c in check if c[0]!=36):
                    stats[1] += 1
                    stats[0] += int(all(x>>(c[-1]-1)&1 for c in check if c[0]==36))
    return stats[0],stats[1]



def joined(k,m,bad):
    n = 6*k+9*m
    rows,binary = [],[]
    for r in range(2):
        for i in range(k):
            a = 3*(r*k+i)+1
            b,h = a+1,a+2
            binary.extend([(-a,h),(-b,h)])
            binary.extend((b,3*(r*k+j)+1) for j in range(i+1,k))
            for j in range(m):
                x = 6*k+9*j+1
                rows.append((a,b,x))
                for g in (3,6):
                    u,v = n+1,n+2
                    n += 2
                    rows.extend(((-h,-(x+g),u),(-h,-u,v),(-h,-v,x+g)))
                if h==3 and j==0:
                    rows.extend((h,x+t,x+t+1) for t in (0,3,6))
                if h==3 and j==1:
                    rows.extend((-h,x+t if t==0 and not bad else -x-t,-(x+t+1))
                                for t in (0,3,6))
    binary.append((3,3*k+3))
    for j in range(m):
        rows.extend(tuple((1 if v>0 else -1)*(6*k+abs(v)) for v in c) for c in cell(j))
    return n,tuple(rows+binary),tuple(binary)


def closed_form(k,m):
    # A hole forces A0=1 in every cell. At h=0 a pair of private
    # triangles per cell is completely unconstrained.
    D = 2**(k-1)
    base = ((k+2)*D)**2
    free = 16**m
    settings = (2*k+2+(k-1)*free)*(2*k+2+k*free)*D**2
    return (base*42**(m-1)+(settings-base)*21**(m-1))*11


def marked_count(k,m,rows,binary):
    # Enumerate actual binary words, regardless of the effect procedure.
    # Evaluate cell filters independently on all 42 possibilities.
    cellwords = truth(9,cell(),0)
    limit = 6*k+9*m
    core = [[] for _ in range(m)]
    for c in rows:
        if len(c)==3 and max(map(abs,c))<=limit and min(map(abs,c))<=6*k:
            j = (abs(c[-1])-6*k-1)//9
            core[j].append(c)
    classes = Counter()
    for witness in settings(binary):
        off = sum(1-witness[h] for h in range(3,6*k+1,3))
        signature = []
        for j,tests in enumerate(core):
            active = set()
            for row in tests:
                if any(witness[abs(t)]==(t>0) for t in row if abs(t)<=6*k):
                    continue
                active.add(tuple((abs(t)-6*k-9*j-1,t>0) for t in row if abs(t)>6*k))
            signature.append(tuple(sorted(active)))
        classes[tuple(signature),off] += 1
    assert sum(classes.values())==((3*k+2)**2-1)*4**(k-1)
    total = 0
    for (signature,off),copies in classes.items():
        value = copies*16**(m*off)
        for tests in signature:
            value *= sum(all(any(w>>i&1==b for i,b in c) for c in tests) for w in cellwords)
        total += value
    return total


def basics():
    # A chain with two free names at each switch position.
    k = 8
    a,b = tuple(range(k,2*k)),tuple(range(2*k,3*k))
    links = [(-i,i+1) for i in range(1,k-1)]
    links += [(i+1,a[i]) for i in range(k-1)]+[(-i,b[i]) for i in range(1,k)]
    links += [(a[0],b[0]),(a[-1],b[-1])]
    rows = links+[(u,v,3*k) for u,v in zip(a,b)]
    names,tests,_,signals = split_rows(rows,links)
    hist = Counter(tuple(bits[u] or bits[v] for u,v in zip(a,b)) for bits in settings(links))
    assert len(hist)==len(list(effects(names,tests,signals)))==7 and sum(hist.values())==3840
    print("chain binary settings and effects",sum(hist.values()),len(hist),flush=True)
    # A path with a forced hub but independent exposed neighbors.
    fixed = [(1,)]+[(1,i) for i in range(2,13)]
    large = fixed+[(i,13,14) for i in range(2,13)]
    stats = Counter()
    assert offer(large,fixed,stats) is None and stats["effect_overflow"]==1
    assert stats["visited"]==1+sum(map(len,large))
    assert offer(fixed+[(2,3,4,13)],fixed,stats) is None and stats["arity"]==1
    assert list(effects((1,),[(1,1),(-1,-1)],{(1,)}))==[]
    return stats



def prior(n,rows):
    from refuting_a_prism_switch_with_two_residual_bits import UnitTest
    z = UnitTest(rows)
    probes = {v for row in rows if len(row)==2 for x in row for v in (abs(x),-abs(x))}
    learned = {x for x in probes if z.refute(x) is not None}
    assert learned=={-3}
    for pins in ({},{3:1}):
        remaining = closure(rows,pins)
        bound = budget(excess(remaining))
        try:
            BinaryExtension(SimpleNamespace(n=n,clauses=remaining))
        except ValueError as err:
            assert "no successful joint branch" in str(err)
        else:
            raise AssertionError("earlier binary reader succeeded")
        # Every name, including those on the private directed cycles.
        value,x = min((propagated_cost(remaining,x),x) for x in range(1,n+1) if x not in pins)
        print("initial pins, all-singleton price, minimizing site, budget",pins,value,x,bound,flush=True)
        assert value>=bound


def check(k,negative,receive=True):
    m = k+5
    n,rows,binary = joined(k,m,negative)
    triples = rows[:-len(binary)]
    assert len(set(frozenset(map(abs,c)) for c in rows))==len(rows)
    assert len({t for c in rows for t in c})==2*n
    assert clean(n,binary,triples,range(len(triples)))==(binary,tuple(range(len(triples))))
    E = m*(14*k+27)+6
    assert len(triples)==E
    assert ((3*k+2)**2-1)*4**(k-1)>sum(map(len,rows))
    total = 0 if negative else closed_form(k,m)
    if k==3:
        assert marked_count(k,m,rows,binary)==total
        prior(n,rows)
    signed,rename = scramble(n,rows)
    if receive:
        rec = forward(n,signed,negative)
        quota = branch_measure(rec)
        assert quota[0]>quota[1]
        print("actual labels and previous pin quota",len(rec.triples),quota,flush=True)
        try:
            BinaryPair(rec)
        except ValueError as err:
            assert "no successful joint branch" in str(err)
        else:
            raise AssertionError("old reader accepted")
        p = EffectPair(rec)
        d = p.other
        assert p.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in signed)
    else:
        d = EffectExtension(SimpleNamespace(n=n,clauses=signed))
    assert d.stats["effects"]==4*k*(k+1)
    assert d.stats["paid"]==4*k*(k+1)*m*budget(27)<d.stats["budget"]==budget(E)
    assert d.stats["expensive"]==1
    word = d.solve({})
    assert (word is None)==negative
    print("banks, sign, names, clauses, settings, marked count, actual cost",
          k,negative,n,len(rows),((3*k+2)**2-1)*4**(k-1),total,d.stats,flush=True)
    if not word:
        return
    if receive:
        chosen = p.g.lift(p.g.complete(word))
        assert (rec.marker in chosen)^rec.inverted
        assert all(len({rec.triples[i][h] for i in chosen})==len(rec.triples)//3 for h in range(3))
    def solve(pins):
        converted = {abs(rename[x]):b^(rename[x]<0) for x,b in pins.items()}
        return d.solve(converted)
    # Every pair of private bits is free when this h is zero.
    u = 6*k+9*m+4*m+1
    for x,y in product((0,1),repeat=2):
        assert solve({6:0,u:x,u+1:y})
    assert not solve({6:1,u:0,u+1:1})
    assert not solve({3:0})
    # Many solutions to one effect. Pin each a_i freely while all b,h are one.
    pins = {i:1 for i in range(1,6*k+1) if i%3!=1}
    for t in range(2*k+1):
        assert solve(pins|{3*i+1:int(i>=t) for i in range(2*k)})


def small():
    for negative in (False,True):
        n,rows = tiny(negative)
        best = min(propagated_cost(rows,x) for x in range(1,n+1))
        assert best==34986
        d = EffectExtension(SimpleNamespace(n=n,clauses=rows))
        assert d.stats["effects"]==6 and d.stats["paid"]==25758
        print("compact price after propagation, independent profile sizes",
              best,tiny_count(rows),flush=True)
        for x,y in product((0,1),repeat=2):
            assert bool(d.solve({36:x,37:y}))!=negative


if __name__=="__main__":
    print("limit controls",basics(),flush=True)
    small()
    for bad in (False,True):
        check(3,bad)
    check(4,False,False)
