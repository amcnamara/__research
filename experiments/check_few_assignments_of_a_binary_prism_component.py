"""Small lists of binary choices versus the strongest earlier guard tests."""
from collections import Counter
from itertools import combinations, product
from types import SimpleNamespace
from random import Random

from branching_on_few_assignments_of_a_binary_prism_component import (
    BinaryExtension, BinaryPair, settings, trial)
from branching_on_components_of_a_received_signed_prism_guard import components, excess, restrictions
from check_component_branches_of_the_signed_prism_guard import forward, branch_measure, scramble, truth
from conditional_implication_moments import restrict
from adaptive_implication_pins import clean
from two_constant_words_at_the_signed_prism_marker import ConstantPair
from numbered_measurements_for_unbalanced_prism_guards import cell
from paying_for_unbalanced_branches_of_a_signed_prism_guard import (
    CombinedExtension, CombinedPair, budget, price)


def specimen(k,negative,small=False):
    # The small control of width one has just two selector names.
    m = 2*k+1 if small else 3*k+2
    r = 2*k+int(not small)
    switches = list(range(9*m+1,9*m+1+r))
    rows = [c for j in range(m) for c in cell(j)]
    for bank in switches[:k],switches[k:2*k]:
        rows.extend((-a,-b) for a,b in combinations(bank,2))
    rows.append((-switches[0],-switches[k]))
    if not small:
        rows.append((-switches[0],-switches[-1]))
    n = 9*m+r
    ports = {}
    for i,s in enumerate(switches):
        for j in range(m):
            a = 9*j+1
            if (j<2*k and i==j) or (not small and i==2*k and j==m-1):
                edit = not negative and j==m-1
                rows.extend((-s,a+h if edit and h==0 else -(a+h),-(a+h+1))
                            for h in (0,3,6))
            elif (small and i==0 and j==m-1) or (not small and i==2*k and j==m-2):
                edit = small and not negative
                rows.extend((s,-a-h if edit and h==3 else a+h,a+h+1)
                            for h in (0,3,6))
            else:
                x = a+(i*(1+3*j)+5*j)%9
                u,v = n+1,n+2
                n += 2
                ports[i,j] = x,u,v
                rows.extend(((s,-x,u),(s,-u,v),(s,-v,x)))
    return n,tuple(rows),switches,ports


def closure(rows,pins):
    while True:
        rows = restrict(rows,pins)
        if () in rows:
            return None
        pins = {}
        for row in rows:
            if len(row)==1:
                v = abs(row[0])
                b = int(row[0]>0)
                if pins.get(v,b)!=b:
                    return None
                pins[v] = b
        if not pins:
            return rows


def propagated_cost(rows,x):
    endings = [closure(rows,{x:b}) for b in (0,1)]
    return price([components(end) for end in endings if end is not None])


def count(k,bad,small):
    # Independent count by restricting the final cell. Each inactive directed
    # triangle copies its cell bit. Each active one frees two distinct bits.
    if bad:
        return 0
    support = truth(9,cell(),0)
    tests = 0
    for w in support:
        z = w^(8 if small else 1)
        end = ((z>>j)&3 for j in (0,3,6))
        tests += all(d!=0 for d in end) if small else all(d!=3 for d in end)
    if small:
        return 42**(2*k)*tests
    return 42**(3*k+1)*tests*4**(3*k)


def gate(k,bad,small=False,*,received=True):
    n,rows,s,ports = specimen(k,bad,small)
    assert len(set(frozenset(map(abs,c)) for c in rows))==len(rows)
    assert {z for c in rows for z in c}==set(range(1,n+1))|set(range(-n,0))
    binary = tuple(c for c in rows if len(c)==2)
    triples = tuple(c for c in rows if len(c)==3)
    assert len(components(binary))==1
    e = len(triples)
    if k<=2:
        # Singleton-pattern cleaning using the genuine received binary background.
        assert clean(n,binary,triples,range(e))==(binary,tuple(range(e)))
    if k<=3:
        direct = min(price(restrictions(rows,x)) for x in range(1,n+1))
        after = min(propagated_cost(rows,x) for x in range(1,n+1))
        assert direct>=budget(e) and after>=budget(e)
    else:
        direct = after = None
    labels = quota = None
    if received:
        signed,rename = scramble(n,rows)
        rec = forward(n,signed,bad)
        labels = len(rec.triples)
        quota = branch_measure(rec)
        assert quota[0]>quota[1]
        for old,message in ((CombinedPair,"no strict"),(ConstantPair,"mixed proper")):
            try:
                old(rec)
            except ValueError as exc:
                assert message in str(exc)
            else:
                raise AssertionError("prior reader passed")
        pair = BinaryPair(rec)
        assert pair.g.clauses==tuple(tuple(sorted(c,key=abs)) for c in signed)
        d = pair.other
    else:
        rename = list(range(n+1))
        d = BinaryExtension(SimpleNamespace(n=n,clauses=rows))
    assert isinstance(d,BinaryExtension)
    choices = k*k+2*k if small else 2*k*k+3*k
    m = 2*k+1 if small else 3*k+2
    assert d.stats["accepted"]==1 and d.stats["settings"]==choices
    assert d.stats["arms"]==choices and d.stats["cost"]==m*choices*budget(27)
    assert d.stats["limit"]==budget(e) and e==3*m*(len(s)+9)
    support,arms = d.parts[0]
    def undo(data,x):
        return data[abs(rename[x])]^(rename[x]<0)
    assert len(support)==n
    assert all(set(bits)=={abs(rename[x]) for x in s} for bits,_ in arms)
    active = [tuple(int(undo(bits,x)) for x in s) for bits,y in arms if y.solve(bits)]
    ideal = (0,)*(2*k) + (() if small else (1,))
    assert active==([] if bad else [ideal])
    yes = d.solve({})
    assert (yes is None)==bad
    if yes:
        ans = [None]+list(yes)
        assert all(any(undo(ans,abs(t))==(t>0) for t in c) for c in rows)
        if received:
            sel = pair.g.lift(pair.g.complete(yes))
            assert (rec.marker in sel)^rec.inverted
            for j in range(3):
                assert len({rec.triples[i][j] for i in sel})==labels//3
        if not small:
            # Hot-setting private bits must be left free by the extension test.
            a,b = ports[len(s)-1,0][1:]
            for x,y in product((0,1),repeat=2):
                assert d.solve({abs(rename[a]):x,abs(rename[b]):y}) is not None
    print("width, small, sign, primaries, clauses, labels, pins, baseline, propagated, count, budget",
          k,small,bad,n,len(rows),labels,quota,direct,after,count(k,bad,small),d.stats,flush=True)


def witnesses():
    n,rows,s,ports = specimen(3,False)
    def model(k,group):
        out = dict.fromkeys(s,0)
        out[s[-1]] = 1
        for i in range(11):
            ones = (group,) if i==k else (0,)
            for j in range(9):
                out[9*i+1+j] = int(j//3 in ones)
        for (t,_),(x,u,v) in ports.items():
            out[u] = out[v] = out[x] if not out[s[t]] else 0
        return out
    # All one-hot constant groups pass in a regular cell. The penultimate
    # cell is unconstrained when the last switch is hot. Last cell uses 100.
    for k in range(10):
        models = [model(k,g) for g in range(3)]
        def sat(w):
            return all(any(w[abs(t)]==(t>0) for t in r) for r in rows)
        assert all(map(sat,models))
        assert not sat({x:sum(w[x] for w in models)>=2 for x in models[0]})
        # Grant arbitrary exposure of all outside values on this witness.
        keep = set(range(9*k+1,9*k+10))
        for (j,c),(_,u,v) in ports.items():
            if c==k:
                keep.update((u,v))
        assert len({tuple(w[x] for x in w if x not in keep) for w in models})==1
    print("ten disjoint majority obstructions",flush=True)


def stopping():
    # Overflow of an exponentially large list and enough zero-cost arms
    # to make counting complete assignments separately important.
    path = tuple((-i,-(i+1)) for i in range(1,25))
    stats = Counter()
    assert trial(path+((1,2,3),),path,stats,31) is None
    assert stats["overflow"]==1 and stats["settings"]==32
    merged = tuple((i,i+1) for i in range(1,6))
    stats = Counter()
    arms,cost = trial(merged+((1,2,3),),merged,stats,60)
    assert cost==0 and len(arms)==21
    assert all(not r for _,r in arms)
    # False binary constraints close the component, without conditioning on a model.
    empty = BinaryExtension(SimpleNamespace(n=4,clauses=((1,),(-1,),(1,2,3),(-1,-2,-3))))
    assert empty.solve({}) is None
    tested = 0
    for n in range(2,9):
        rng = Random(14+n)
        for _ in range(16):
            binary = tuple((i*rng.choice((-1,1)),(i+1)*rng.choice((-1,1)))
                           for i in range(1,n))
            expected = truth(n,binary,0)
            answers = [sum(b<<(i-1) for i,b in a.items()) for a in settings(binary)]
            assert set(answers)==expected and len(answers)==len(expected)
            tested += len(answers)
    print("overflow, indistinguishable residuals, independent binary assignments",32,len(arms),tested,flush=True)


if __name__=="__main__":
    stopping()
    witnesses()
    for bad in (False,True):
        gate(1,bad,True)
        gate(2,bad)
        gate(3,bad,received=False)
        gate(4,bad,received=False)
