"""Audit simultaneous branching, vanished names and a bounded local refutation."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from types import SimpleNamespace

from branching_on_few_assignments_of_a_binary_prism_component import BinaryExtension, trial
from refuting_a_prism_switch_with_two_residual_bits import TwoBitExtension, UnitTest


def fresh(k, edited, seed):
    """Choose contacts in a deliberately different order and randomize the signs."""
    names = {}
    def key(*a):
        if a not in names:
            names[a] = len(names)+1
        return names[a]
    rows = []
    def forbid(variables, pattern):
        rows.append(tuple((-1 if b else 1)*v for v, b in zip(variables, pattern, strict=True)))
    bank = [key("switch", i) for i in range(2*k+1)]
    for i, j in combinations(range(len(bank)), 2):
        if i//k == j//k or (i == 0 and j % k == 0):
            forbid([bank[i], bank[j]], (1, 1))
    for j in reversed(range(3*k+2)):
        group = [[key(j, a, b) for b in range(3)] for a in range(3)]
        for ix in product(range(3), repeat=3):
            forbid([row[i] for row, i in zip(group, ix)], [sum(ix) % 3 != 0]*3)
        for i, s in enumerate(bank):
            if i == j < 2*k or (i == 2*k and j >= 3*k):
                for g, (x, y, _) in enumerate(group):
                    high = j != 3*k
                    flip = g == 0 and j == 3*k+1 and edited
                    forbid([s, x, y], [high, high ^ flip, high])
                continue
            a, b = divmod((i+j*(3*i+5)) % 9, 3)
            ring = [key(j, "priv", i, p) for p in range(2)] + [group[a][b]]
            for x, y in zip(ring, ring[1:]+ring[:1]):
                forbid([s, x, y], (0, 1, 0))
    rng = Random(seed)
    pool = [0, *rng.sample(range(1, len(names)+1), len(names))]
    for i in range(1, len(pool)):
        if rng.randrange(2):
            pool[i] *= -1
    rng.shuffle(rows)
    signed = tuple(tuple(pool[abs(x)]*(1 if x>0 else -1)
                         for x in rng.sample(r, len(r))) for r in rows)
    return signed, {x:pool[i] for x, i in names.items()}


def components(rows):
    by = defaultdict(list)
    for i, c in enumerate(rows):
        for lit in c:
            by[abs(lit)].append(i)
    seen = set()
    for i in range(len(rows)):
        if i in seen:
            continue
        part = []
        todo = [i]
        while todo:
            j = todo.pop()
            if j not in seen:
                seen.add(j)
                part.append(rows[j])
                for x in rows[j]:
                    todo.extend(by.pop(abs(x), ()))
        yield tuple(part)


def support(rows):
    return {abs(x) for c in rows for x in c}


def restrict(rows, yes, close=True):
    forced = set(yes)
    while True:
        if any(-x in forced for x in forced):
            return None, forced
        rows = [tuple(x for x in r if -x not in forced) for r in rows if forced.isdisjoint(r)]
        if () in rows:
            return None, forced
        units = {r[0] for r in rows if len(r)==1}
        if not close or not units:
            return rows, forced
        forced.update(units)


def cost(e):
    return e*(2*e-1)


def prices(rows, close=True):
    out = {}
    for x in support(rows):
        parts = []
        for y in (x,-x):
            sub, _ = restrict(rows,{y},close)
            parts.extend(sum(len(c)==3 for c in part) for part in components(sub or []))
        out[x] = sum(map(cost,parts))
    return out


def leaf(rows, bits):
    """Free names left by a disappearing clause are still counted."""
    reduced, forced = restrict(rows, [])
    if reduced is None:
        return
    left = bits - {abs(x) for x in forced}
    if not reduced:
        for vals in product((1,-1), repeat=len(left)):
            yield forced | {x*b for x,b in zip(left,vals)}
        return
    v = min(reduced,key=len)[0]
    for sign in (-1,1):
        for word in leaf([*reduced,(sign*v,)], left):
            yield forced | word


def direct(rows):
    switches = sorted(support(r for r in rows if len(r)<=2))
    stats = Counter()
    products = []
    for assignment in product((0,1),repeat=len(switches)):
        yes = {i if bit else -i for i,bit in zip(switches,assignment)}
        r, _ = restrict(rows, yes)
        if r is None:
            continue
        free = support(rows)-set(switches)-support(r)
        tables = []
        ways = 1 << len(free)
        for part in components(r):
            stats["price"] += cost(sum(len(c)==3 for c in part))
            tables.append(list(leaf(part,support(part))))
            ways *= len(tables[-1])
        if ways:
            products.append((yes, tables, free))
        stats["settings"]+=1
        stats["live"]+=bool(ways)
        stats["words"]+=ways
    return stats, products

def possible(tables, pins):
    bad = {x if b==0 else -x for x,b in pins.items()}
    return any(yes.isdisjoint(bad) and
               all(any(choice.isdisjoint(bad) for choice in tab) for tab in parts)
               for yes,parts,_ in tables)


def check_word(rows, word, pins):
    assert all(word[x-1]==b for x,b in pins.items())
    assert all(any(word[abs(x)-1]==(x>0) for x in c) for c in rows)


def failed_literals(rows, labels, edited, ext, k, exhaustive):
    queue = UnitTest(rows)
    switches = [labels["switch",i] for i in range(2*k+1)]
    rejected = {*switches[:-1],-switches[-1]}
    if not edited:
        rejected.add(switches[-1])
    assert rejected == ext.rejections.keys()
    tests = 0
    for q, (x,y) in ext.rejections.items():
        pool = queue.isolated(q)
        assert len(pool)==6 and x in pool and y in pool
        rem, known = restrict(rows,[q])
        assert rem is not None and queue.close([q])==known
        for u,v in product((x,-x),(y,-y)):
            assert restrict(rem,[u,v])[0] is None
        if exhaustive:
            for a in support(rows)-{abs(s) for s in known}:
                for v in (a,-a):
                    assert queue.close([q,v]) is not None
                    tests += 1
    return tests


def small(edited):
    k = 2
    rows, labels = fresh(k, edited, 129467)
    assert len(rows)==340 and len(labels)==145
    assert support(rows)==set(range(1,146))
    assert min(prices(rows,False).values()) == 388752
    assert min(prices(rows).values()) == 309336
    stats, tables = direct(rows)
    assert stats == Counter(price=160272, settings=14, live=int(edited),
                            words=int(edited)*11*42**7*4**6)
    old = BinaryExtension(SimpleNamespace(n=len(labels), clauses=rows))
    assert (old.stats["arms"], old.stats["cost"], old.stats["limit"]) == (14,160272,225456)
    new = TwoBitExtension(len(labels), rows)
    extra = failed_literals(rows, labels, edited, new, k, True)
    n = len(labels)
    switches = sorted(support(c for c in rows if len(c)==2))
    controls = [{x:b} for x in range(1,n+1) for b in (0,1)]
    controls.extend(dict(zip(switches,v)) for v in product((0,1),repeat=len(switches)))
    rng = Random(9061)
    for r in range(60):
        controls.append({x:rng.randrange(2) for x in rng.sample(range(1,n+1),r)})
    ref = old.extension()
    assert bool(ref)==edited
    prefixes = [tuple((ref or [0]*n)[:i]) for i in range(n+1)]
    if edited:
        yes, tab, free = tables[0]
        assert len(yes)==5 and sorted(map(len,tab))==[11]+[42]*7
        assert free=={abs(labels[j,"priv",2*k,p]) for j in range(3*k) for p in (0,1)}
        for bits in product((0,1),repeat=len(free)):
            pins = dict(zip(sorted(free),bits))
            word = list(ref)
            for x,b in pins.items():
                word[x-1] = b
            check_word(rows,word,pins)
            if rng.randrange(64)==0:
                controls.append(pins)
        prefixes.extend(tuple(ref[:i])+(ref[i]^1,) for i in range(n))
    tally = Counter()
    for pins in controls:
        ok = possible(tables,pins)
        tally[ok] += 1
        for solver in old,new:
            word = solver.solve(pins)
            assert ok==(word is not None)
            if ok:
                check_word(rows,word,pins)
    for prefix in prefixes:
        pins = dict(enumerate(prefix,1))
        ok = possible(tables,pins)
        tally[ok] += 1
        for solver in old,new:
            word = solver.extension(prefix)
            assert ok==(word is not None)
            if ok:
                check_word(rows,word,pins)
    print("small",edited,stats,"independent pins and prefixes",tally,"extra signs",extra)


def duplicates():
    rows = ((1,2), (1,2,3))
    images, amount = trial(rows,rows[:1],Counter(),8)
    assert amount==0 and len(images)==3 and not any(r for _,r in images)
    stats, tables = direct(rows)
    assert stats["words"]==6 and len(tables)==3
    assert all(free=={3} for _,_,free in tables)
    assert sum(possible(tables,dict(enumerate(bits,1)))
               for bits in product((0,1),repeat=3))==6

def continuation(k, labels):
    """Independently construct a signed solution. Vary the designated full group."""
    def full(cell, group):
        return group==(cell % 3 if cell<3*k+1 else 0)
    def yes(name):
        if name[0]=="switch":
            return name[1]==2*k
        if name[1]!="priv":
            return full(name[0],name[1])
        j, _, i, h = name
        return full(j, ((i+j*(3*i+5))%9)//3) if i<2*k else (h+j)%2
    return {a:(x if yes(a) else -x) for a,x in labels.items()}


def protected():
    k, t = 64, 3
    rows, labels = fresh(k, True, 54945)
    word = continuation(k,labels)
    truth = set(word.values())
    assert all(not truth.isdisjoint(c) for c in rows)
    scale = 3*(3*k+2)*(2*k+10)
    bound = (3*(3*k-1-t)*(k+8-t),3*(3*k-1-t)*(2*k+6-t))
    assert sum(map(cost,bound))>cost(scale)
    assert scale==sum(len(r)==3 for r in rows)
    unit = UnitTest(rows)
    # Touch a cross-link, an opposite-bank contact interior and a third owner.
    cross = (("switch",0),(1,"priv",k+1,1),(k+1,0,0))
    worst = ((k+2,"priv",0,0),(k+3,"priv",2*k,1),(k+4,1,2))
    splits = [("switch",2),("switch",k+9),(7,0,2),(8,"priv",k+12,0),
              (9,"priv",2*k,1)]
    for attacks in cross, worst:
        touched = {a[0] for a in attacks if a[0]!="switch"}
        def safe(x):
            if x[0]=="switch":
                return x[1] not in {0,k,2*k} | touched and x not in attacks
            return x[0]<3*k and x[0] not in touched
        hidden = {abs(v) for x,v in word.items() if safe(x)}
        for reveal in ([word[x] for x in attacks],[v for x,v in word.items() if not safe(x)]):
            known = unit.close(reveal)
            assert known <= truth and not hidden & set(map(abs,known))
            result = []
            for name in splits:
                assert safe(name)
                left = []
                for v in (word[name],-word[name]):
                    forced = unit.close([*reveal,v])
                    assert forced is not None
                    rest, _ = restrict(rows,forced,False)
                    assert rest and min(map(len,rest))>=2
                    left.append(max(sum(len(c)==3 for c in part) for part in components(rest)))
                assert min(left)>=bound[0] and max(left)>=bound[1]
                result.append(tuple(left))
            print("pinned",len(reveal),"largest signed residuals",result)


def local():
    for high in (True,False):
        rows = [tuple((3*g+1+x)*(-1 if sum(i)%3 else 1) for g,x in enumerate(i))
                for i in product(range(3),repeat=3)]
        rows += [tuple((3*g+j)*(-1 if high else 1) for j in (1,2)) for g in range(3)]
        for i in range(1,10):
            assert all(restrict(rows,[x])[0] is not None for x in (i,-i))
        for guesses in product((1,-1),(4,-4)):
            assert restrict(rows,guesses)[0] is None


def main():
    duplicates()
    local()
    for edit in True,False:
        small(edit)
        for k in (3,10):
            rows, labels = fresh(k,edit,73862+k)
            ext = TwoBitExtension(len(labels),rows)
            failed_literals(rows,labels,edit,ext,k,False)
            word = ext.extension()
            assert bool(word)==edit
            if edit:
                check_word(rows,word,{})
            print("learned",k,edit,len(ext.rejections),"names",len(labels))
    protected()


if __name__ == "__main__":
    main()
