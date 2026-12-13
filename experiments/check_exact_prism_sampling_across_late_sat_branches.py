"""Independent Boolean enumeration and original measured tests of late fork costs."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random
from sys import argv
from types import SimpleNamespace

from check_unpadded_six_use_routes_and_high_width_contacts import (
    PassThrough, SixGuard, control, grid, previous, closure, data,
    actual_program, CheckBundles, all_pivots_true, ok)
from check_the_two_directed_cycles_of_a_mixed_prism_guard import (
    SignedPaths, shuffle, solutions, narrow)
from count_the_remaining_pools_of_a_six_use_prism_guard import ActiveFiber
from paying_for_blue_fork_search_in_a_serial_prism import (
    BlueSearch, PaidForks, PaidPair, maximal, dyadic_pair)
from reading_a_single_viable_pair_in_an_unpadded_six_use_prism_guard import (
    ShortCore, pin_rails, forced, pool_cube, canonical)
from reaching_a_late_exhaustive_search_on_the_guarded_prism import binary_parts
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import propagate


def switched(n,formula,force=True):
    """The all-one source word works in either version."""
    z=n+1
    m=z
    rows=[]
    for row in formula:
        if len(row)==3:
            m+=1
            a,b,c=row
            rows.extend(((z,a,-m),(m,b,c)))
        else:
            rows.append((z,*row))
    if force:
        rows.extend((-z,j) for j in range(1,m+1) if j!=z)
    return SixGuard.compile(m,rows)


def real_pair():
    for c,w in (((-1,-1,-1),35070928934978),((1,-1,-1),38147315482370)):
        yield switched(1,[(1,1,1),c],False),w


def half_test(g,words):
    """All switch pins in the earlier LatePair test, worklist propagation.

    After activation all residual exact-one rows here have distinct sites.
    Detecting a surviving ternary or conflict suffices to decline that pin.
    """
    pins,rows = g.propagate(1)
    at = defaultdict(list)
    for i,c in enumerate(rows):
        assert 2<=len(c)==len(set(c))<=3
        for x in c:
            at[x].append(i)
    ternary = sum(len(c)==3 for c in rows)

    powers = Counter()

    def price(x,v):
        bits = {}
        stack = [(x,v)]
        touch = set()
        count = ternary
        while stack:
            name,b = stack.pop()
            if name in bits:
                if bits[name]!=b:
                    return None
                continue
            bits[name] = b
            for i in at[name]:
                c = rows[i]
                if len(c)==3 and i not in touch:
                    touch.add(i)
                    count -= 1
                target = 1-sum(bits.get(y,0) for y in c)
                rest = [y for y in c if y not in bits]
                if not 0<=target<=len(rest):
                    return None
                if target==0 or len(rest)==1:
                    stack.extend((y,target) for y in rest)
        if not count:
            pin,live = propagate(rows,{x:v})
            assert pin==bits and all(len(c)==2 for c in live)
            groups = binary_parts(g.names-pins.keys()-bits.keys(),live)
            if groups is not None:
                # The incumbent requires the same probes to determine each side,
                # hence both sides together have at most twice this easy volume.
                k = len(groups)
                assert (2<<k)<words
                powers[k]+=1
        return count

    counts = Counter()
    for i,x in enumerate(sorted(g.names-pins.keys())):
        for v in (0,1):
            j = price(x,v)
            if i%1379==0:
                test = propagate(rows,{x:v})
                assert j==(None if test is None else sum(len(c)==3 for c in test[1]))
            counts[j] += 1
    return sum(counts.values()),counts[None],counts[0],dict(powers)


def axes(g,p):
    """The free lock times the three possible red split/merge outcomes."""
    split,j,k = g.routes.forks[0]
    merge, = g.routes.red[j]
    at = [g.positions[u] for u in (split,merge)]
    locks = [bits for bits in p.prefixes() if bits[:2]==(1,0)]
    assert len(locks)==4 and tuple(sum(x)%2 for x in zip(*locks))!=(0,)*7
    out = []
    for left,right in ((0,0),(0,1),(1,1)):
        w = list(g.encode((left,1,1,1)))
        w[at[1]] = right
        assert tuple(w[i] for i in at)==(left,right)
        for option in locks:
            u = tuple(option)+tuple(w[7:])
            assert ok(u,g.clauses)
            out.append(u)
    return out


def codes(rec,g,words):
    """Same signed completion as first_code, updating just the incident rows."""
    pins,rows = g.propagate(1)
    at = defaultdict(list)
    for row in rows:
        assert len(set(row))==len(row)
        for x in row:
            at[x].append(row)
    result = [g.lift(g.default)]
    labels = []
    for word in words:
        values = pins.copy()
        work = list(zip(g.primary,word,strict=True))
        while work:
            x,b = work.pop()
            if x in values:
                assert values[x]==b
                continue
            values[x] = b
            for row in at[x]:
                missing = [y for y in row if y not in values]
                rem = 1-sum(values.get(y,0) for y in row)
                assert 0<=rem<=len(missing)
                if rem==0 or len(missing)==1:
                    work.extend((y,rem) for y in missing)
        assert values.keys()==g.names
        assert all(sum(values[x] for x in row)==1 for row in g.rows)
        if len(result)<=4:
            result.append(g.lift({x for x,b in values.items() if b}))
        else:
            labels.append(values)
    assert len(labels)==12
    for x in g.names:
        lock_free = all(len({labels[4*i+j][x] for j in range(4)})==1 for i in range(3))
        split_free = all(len({labels[4*i+j][x] for i in range(3)})==1 for j in range(4))
        assert lock_free or split_free
    for sel in result:
        assert len(sel)*3==len(rec.triples)
        for j in range(3):
            assert len({rec.triples[i][j] for i in sel})==len(sel)
    return result


class Restart:
    """Force thermal proposal and restart, then the ordinary first return."""
    def __init__(self,credit):
        self.credit = credit
        self.j = 0

    def randrange(self,n):
        self.j += 1
        if self.j in (1,3):
            assert n in (28,730)
            return 0 if self.j==1 else n-1
        assert self.j in (2,4) and n==3+self.credit
        return 1

    def getrandbits(self,k):
        if self.j==1:
            self.remaining -= k
            assert self.remaining>=0
            return 0
        assert self.remaining==0
        assert self.j==4 and k==1
        return 1


def measured(g,expected,inv):
    program = actual_program(g.N,g.clauses,inv)
    rec = data(SimpleNamespace(program=program))
    r = PaidPair(rec)
    assert r.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in g.clauses)
    rule = r.rule
    p = rule.p
    assert not previous(g.N,r.g.clauses)
    assert not previous(g.N,closure(r.g.clauses,pin_rails(p)|forced(p)))
    try:
        ShortCore(p)
    except ValueError as e:
        assert "large surviving route component" in str(e)
    else:
        raise AssertionError("old chart fits")
    bounds = half_test(r.g,expected)
    weights = list(rule.late_weights())
    assert expected==2+rule.credit+sum(weights)
    assert r.rule.floor_coin(PassThrough([(3+rule.credit,0),(3+rule.credit+weights[0],0)]))==1
    print("old half pins, conflicts, all binary, free dimensions",bounds,
          "W, credit, other groups",expected,rule.credit,len(weights),flush=True)
    z = g.positions[g.routes.branches[1][0]]+1
    words = [(0,)*g.N,(1,)*g.N]
    lower = {rule.first[z]}
    w = ActiveFiber(p,rule.first).unrank(0)
    words.append(tuple(w[x] for x in range(1,g.N+1)))
    other = next(w for w in rule.search.groups() if w!=rule.first)
    for bits in rule.search.groups():
        if bits[z] not in lower:
            other = bits
            break
    lower.add(other[z])
    assert lower==({1} if expected==35070928934978 else {0,1})
    f = ActiveFiber(p,other)
    w = f.unrank(f.mass-1)
    words.append(tuple(w[x] for x in range(1,g.N+1)))
    assert all(ok(w,g.clauses) for w in words)
    selections = codes(rec,r.g,words+axes(g,p))
    assert len(set(selections))==5
    assert Counter(int(rec.marker in w)^inv for w in selections)=={0:1,1:4}
    packing = CheckBundles(program)
    taps = Counter(packing.verify(w,int(j!=0)) for j,w in enumerate(selections))
    assert taps=={(0,0):1,(0,1):4}
    n = packing.N
    spare = len(packing.first)-3-3*packing.V
    rec.unit = 3**(spare+3)<<packing.V
    rec.fiber = SimpleNamespace(logical_count=1<<(n-len(packing.links)))
    rec.law = SimpleNamespace(N=n,q=Fraction(1,1<<(7*(2*n+31))))
    tape = Restart(rule.credit)
    tape.remaining = 7*(2*n+31) + packing.V - n + len(packing.links)
    assert r.draw(tape)==(1,0)
    print("inversion, tapped values, z",inv,taps,lower,flush=True)


def prints():
    all_pivots_true()
    for g,w in real_pair():
        for inv in (False,True):
            measured(g,w,inv)

def table(rows):
    """Direct unit-restriction enumeration independent of fork grouping."""
    p = SignedPaths(rows)
    q = BlueSearch(p)
    expected = {frozenset(w.items()) for w in solutions(q.rows,p.core)}
    witnesses = list(q.groups())
    assert set(frozenset(w.items()) for w in witnesses)==expected
    assert len(witnesses)==len(expected)
    return p,q,witnesses


def exact(rule,W):
    total = 3+rule.credit
    miss = Fraction(1,total)
    tape = [(total,0)]
    for weight in rule.late_weights():
        miss *= Fraction(total,total+weight)
        total += weight
        assert miss==Fraction(1,total)
        tape.append((total,weight))
    assert total==1+W
    assert rule.floor_coin(PassThrough([(tape[0][0],1)]))==1
    assert rule.floor_coin(PassThrough(tape))==0
    if len(tape)>1:
        size,z = tape[-1]
        tape[-1] = size,z-1
        assert rule.floor_coin(PassThrough(tape))==1


def fixed_controls():
    thin = SixGuard.compile(3,[(1,)])
    clauses = control()+[grid(1),thin,SixGuard.compile(1,[(1,),(-1,)])]
    for g,W in zip(clauses,(11234,6806,595060390658,16139522,2),strict=True):
        p,q,words = table(g.clauses)
        weights = [ActiveFiber(p,w).mass for w in words]
        assert 2+sum(weights)==W
        histogram = Counter()
        for w,m in zip(words,weights,strict=True):
            c = sum(k for k,_ in pool_cube(p,canonical(p,w)))
            assert q.advance<=m and (m//4)**6>=7**c
            assert 5*len(q.pins)+q.occurrences<=2*c+4
            histogram[sum(all(not w[x] for x in d) for d in p.routes[0].values()
                          if len(d)==2)]+=1
        if g is thin:
            assert histogram=={0:4,1:4,2:1}
        exact(PaidForks(g.clauses,decision=W>2),W)
        if words:
            exact(PaidForks(g.clauses),W)
            exact(PaidForks(g.clauses,core=words[-1]),W)
        print("n W core count mask count advance double-zero census",
              g.N,W,len(words),q.scans,q.advance,histogram,flush=True)


def signed_controls():
    """Exhaust each projected mask. Check when the first two paths miss."""
    rng = Random(331)
    cases = active = empty = missed = 0
    for n in range(1,5):
        for i in range(14):
            data = [tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(1,3)))
                    for _ in range(n+1)]
            g = SixGuard.compile(n,data)
            rows,_ = shuffle(g.clauses,4051+cases)
            p,q,words = table(rows)
            assert q.scans==1<<n
            assert bool(words)==any(ok(w,data) for w in product((0,1),repeat=n))
            for pin in q.masks():
                sub = list(q.at(pin))
                value = maximal(narrow(q.rows,pin),q.free)
                assert (value is not None)==bool(sub)
                if sub:
                    for x in q.free:
                        assert value[x]==max(w[x] for w in sub)
                else:
                    empty += 1
            if words:
                try:
                    PaidForks(rows)
                except ValueError as err:
                    assert "neither extremal" in str(err)
                    missed += 1
                chosen = PaidForks(rows,core=words[0])
                assert chosen.credit>=q.advance
            active += len(words)
            cases += 1
    assert missed and empty
    print("scrambled, active, empty masks, missed double trial",cases,active,empty,missed)


def switched_counts():
    for g,W in real_pair():
        p,q,words = table(g.clauses)
        sides = Counter()
        masses = Counter()
        near = Counter()
        z = g.positions[g.routes.branches[1][0]]+1
        i,j,k = g.routes.forks[0]
        merge, = g.routes.red[j]
        split,join = (g.positions[u]+1 for u in (i,merge))
        for bits in words:
            sides[bits[z]] += 1
            near[bits[split],bits[join]] += 1
            masses[bits[z]] += ActiveFiber(p,bits).mass
        assert set(near)=={(0,0),(0,1),(1,1)}
        assert 2+sum(masses.values())==W
        assert (0 in sides)==(W==38147315482370)
        print("switched W, cores by z, weights by z, split and merge",
              W,sides,masses,near,flush=True)

    # Requiring all source bits equal one on z=1 leaves a single easy
    # source assignment. The physical core is allowed other completions.
    for n in (1,2,4,8,16,32):
        g = switched(n,[(1,1,1),(-1,-1,-1)])
        rule = PaidForks(g.clauses)
        assert rule.credit>=rule.search.advance>rule.search.scans==1<<(n+3)
        assert rule.floor_coin(PassThrough([(rule.credit+3,1)]))==1
        assert rule.first[g.positions[g.routes.branches[n][0]]+1]==1
        print("unique easy source, n, raw, masks, credit bits",
              n,g.N,rule.search.scans,rule.credit.bit_length(),flush=True)


def thermal():
    """Exact conditional probabilities of every accepted history in small laws."""
    class Again(Exception):
        pass

    class Tape:
        def __init__(self,path):
            self.path = iter(path)

        def randrange(self,n):
            item = next(self.path,None)
            if item is None:
                assert n==c+1
                raise Again
            size,v = item
            assert n==size and 0<=v<n
            return v

        def getrandbits(self,k):
            return self.randrange(1<<k)

    calls = 0
    for d,W,sign,k in product((1,2,3,6),(2,4),(0,1),(5,7)):
        t = (d&-d).bit_length()-1
        c = d>>t
        e = t+k-5
        fiber = SimpleNamespace(logical_count=32,probe=(0,sign),
                                uniform_logical=lambda r:r.getrandbits(5))
        def gap(w):
            return 0 if w//2<d*(W if (w&1)^sign else 1) else 1+w%4
        rec = SimpleNamespace(fiber=fiber,unit=d,
                              law=SimpleNamespace(q=Fraction(1,1<<k),energy=gap,floor=0))
        if d*W>16:
            continue
        trials = Counter()
        target = Counter()
        def run(path,weight,out=None):
            nonlocal calls
            calls += 1
            tape = Tape(path)
            try:
                result = dyadic_pair(lambda r:int(r.randrange(W+1)!=0),rec,tape)
            except Again:
                result = None
            assert result==out and next(tape.path,None) is None
            trials[result] += weight

        def accept(path,weight,xor):
            for a in range(2):
                run(path+[(2,a)],weight/2,(a,a^xor))

        ticket = Fraction(1,c+1)
        for z in range(W+1):
            accept([(c+1,c),(W+1,z)],c*ticket/(1+W),int(z!=0))
        go = [(c+1,0)]
        if e:
            run(go+[(1<<e,1)],ticket*(1-Fraction(1,1<<e)))
            go.append((1<<e,0))
        each = ticket/(1<<e)/(W+1)
        run(go+[(W+1,1)],each*W)
        for w in range(32):
            b = (w&1)^sign
            target[b] += rec.law.q**gap(w)
            path = go+[(W+1,0),(32,w)]
            if not gap(w):
                run(path,each/32)
                continue
            den = 1<<(k*(gap(w)-1))
            if den>1:
                run(path+[(den,1)],each*(den-1)/(32*den))
                path.append((den,0))
            accept(path,each/(32*den),b)
        assert sum(trials.values())==1 and trials[None]<=Fraction(1,2)
        for a,b in product(range(2),repeat=2):
            assert trials[a,b]/(1-trials[None])==target[a^b]/(2*sum(target.values()))
    print("aggregated dyadic thermal paths",calls,flush=True)


if __name__=="__main__":
    if "--count" in argv or not argv[1:]:
        thermal()
        fixed_controls()
        signed_controls()
        switched_counts()
    if "--prints" in argv or not argv[1:]:
        prints()
