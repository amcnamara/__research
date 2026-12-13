"""Truth tables and connected growing tests for common selector orientations."""
from itertools import combinations,product
from types import SimpleNamespace

from a_common_horn_orientation_on_many_prism_selectors import (
    HornExtension,HornJoins,HornPair,heads,hit,orientation)
from check_two_selector_boundaries_in_a_prism_guard import (
    BoundaryExtension,BoundaryPair,branch_measure,budget,cell,clean,excess,
    forward,propagated_cost,scramble,truth)


def specimen(k,width,bad):
    z = k+1
    binary = tuple((z,-i) for i in range(1,k+1))+((-z,z+1),(-z-1,z+2),(-z-2,z))
    rows = list(binary)
    n = k+3
    for j in range(k+2):
        a = n+1
        rows.extend(tuple((1 if v>0 else -1)*(n+abs(v)) for v in c) for c in cell())
        n += 9
        if j>=k:
            rows.extend((1 if j==k else -1,-a if t==0 and not bad and j>k else a+t,a+t+1)
                        for t in (0,3,6))
            continue
        b,c = j+1,(j+1)%k+1
        rows.extend((i,a,a+1) for i in range(1,k+1) if i not in (b,c))
        rows.extend(((-b,a+3,a+4),(-c,a+6,a+7)))
        for _ in range(width):
            u,v = n+1,n+2
            n += 2
            rows.extend(((-b,-(a+3),u),(-b,-u,v),(-b,-v,a+3)))
    return n,tuple(rows),binary

def counts(k,width,bad):
    # Direct products over the actual seven possible nonempty cell restrictions.
    W = truth(9,cell(),0)
    table = {s: sum(all(b or w>>(3*i)&3 for i,b in enumerate(s)) for w in W)
             for s in product((0,1),repeat=3)}
    assert tuple(table.values())==(0,11,11,25,11,25,25,42)
    marked = {}
    for x in product((0,1),repeat=k):
        if not x[0]:
            continue
        cost = 42*sum(bool((w>>3&3) and (w>>6&3) and
                           ((w&3) if bad else (not (w&1) or (w&2)))) for w in W)
        for j in range(k):
            a = all(x[i] for i in range(k) if i not in (j,(j+1)%k))
            cost *= table[a,1-x[j],1-x[(j+1)%k]]
            if not x[j]:
                cost *= 4**width
        if cost:
            marked[x] = cost
    return marked


def learn(names,binary,sites,pins,shrink,*,start=None):
    """Replay the earlier orientation reset and least-model steps.
    The separator is the new deletion forest, shared with the new reader.
    """
    clauses = list(binary)+[(x if v else -x,) for x,v in pins.items() if x in names]
    high = dict.fromkeys(names,1) if start is None else start
    seen = []
    changes = 0
    while True:
        word = {x:1-high[x] for x in names}
        while True:
            conflict = next((c for c in clauses if not hit(c,word)),None)
            if conflict is None:
                for p in sites:
                    value,conflict = p.evaluate(word,pins,shrink)
                    if value is None:
                        break
                if conflict is None:
                    return "solved",changes,seen
                seen.append(conflict)
                clauses.append(conflict)
            active = heads(conflict,high)
            if not active:
                return "false",changes,seen
            if len(active)>1:
                high = orientation(names,clauses)
                if high is None:
                    return "decline",changes,seen
                changes += 1
                assert changes<=2*len(names)*(len(names)-1)
                break
            x, = active
            assert word[x]!=high[x]
            word[x] = high[x]


def opposite():
    from a_common_horn_orientation_on_many_prism_selectors import Interior
    # These four relations exclude the even triples. Choosing all ones works.
    names = {1,2,3}
    cases = ((0,0,0),(0,1,1),(1,0,1),(1,1,0))
    blocks = []
    for j,corner in enumerate(cases):
        h = 3+9*j
        core = [tuple((1 if t>0 else -1)*(h+abs(t)) for t in c) for c in cell()]
        contacts = [((-1 if a else 1)*(i+1),h+3*i+1,h+3*i+2) for i,a in enumerate(corner)]
        blocks.append(Interior(core+contacts,names))
    code,changes,rows = learn(names,[],blocks,{},True)
    assert code=="decline" and len(rows)==4
    assert all(b.evaluate(dict.fromkeys(names,1),{})[0] is not None for b in blocks)
    assert orientation(names,[(1,2,3),(-1,-2,-3)]) is None
    print("feasible orientation refusal",code,changes,rows,flush=True)


def compare(k,width,bad,receive=False):
    from check_few_assignments_of_a_binary_prism_component import closure
    n,rows,binary = specimen(k,width,bad)
    assert len({frozenset(map(abs,row)) for row in rows})==len(rows)
    assert {t for row in rows for t in row}==set(range(1,n+1))|set(range(-n,0))
    triples = rows[len(binary):]
    E = excess(rows)
    assert E==k*(27+k+3*width)+60
    assert clean(n,binary,triples,range(E))==(binary,tuple(range(E)))
    limit = budget(E)
    trials = range(1,n+1) if k<=6 else range(1,k+4)
    single = min((propagated_cost(rows,x),x) for x in trials)
    if k>=5:
        assert single[0]>=limit
    for preset in (False,True):
        if preset and bad:
            continue
        sample = closure(rows,{1:1,k+1:1,k+2:1,k+3:1}) if preset else rows
        try:
            BoundaryExtension(SimpleNamespace(n=n,clauses=sample))
        except ValueError as err:
            assert "no accepted two-selector" in str(err)
        else:
            raise AssertionError("earlier acceptance")
    try:
        HornJoins(rows,shrink=False)
    except ValueError as err:
        assert "no certified common" in str(err)
    else:
        raise AssertionError("raw static rule sufficed")
    test = HornJoins(rows)
    observed = test.solve({})
    assert bool(observed)!=bad
    for shrink in (False,True):
        modes = []
        for start in (dict.fromkeys(test.names,0),dict.fromkeys(test.names,1)):
            code,changes,learned = learn(test.names,test.binary,test.sites,{},shrink,start=start)
            assert code=="decline" or (code=="false")==bad
            if shrink:
                assert code!="decline"
            modes.append((code,changes,len(learned)))
        print("learned, shrink, two orientations",shrink,modes,flush=True)
    exact = counts(k,width,bad)
    assert bool(exact)!=bad
    print("cycle, copies, negative, primaries, clauses, min price, budget, count bits, selectors",
          k,width,bad,n,len(rows),single,limit,sum(exact.values()).bit_length(),len(exact),flush=True)
    if receive:
        signed,rename = scramble(n,rows)
        rec = forward(n,signed,bad)
        p = HornPair(rec)
        d = p.other
        assert isinstance(d,HornExtension)
        quota = branch_measure(rec)
        assert quota[0]>quota[1]
        print("received, labels, earlier pin quota",len(rec.triples),quota,flush=True)
        word = d.solve({})
        assert bool(word)!=bad
        if word:
            recovered = tuple(word[abs(rename[x])-1]^(rename[x]<0) for x in range(1,n+1))
            assert recovered[:k] in exact
            sel = p.g.lift(p.g.complete(word))
            assert (rec.marker in sel)^rec.inverted
            assert all(len({rec.triples[i][j] for i in sel})==len(rec.triples)//3 for j in range(3))
    if k<=6:
        # Direct comparison with every selector pin set, including infeasible requests.
        for q in product((0,1,2),repeat=k):
            pins = {i:v for i,v in enumerate(q,1) if v<2}
            exists = any(all(b[i-1]==x for i,x in pins.items()) for b in exact)
            witness = test.solve(pins)
            assert bool(witness)==exists
            if witness:
                assert all(hit(row,witness) for row in rows)
                assert all(witness[i]==v for i,v in pins.items())
    if not bad and width:
        # The first triangle in the second cell is inactive at selector two equal to zero.
        u = k+3+9+2*width+9+1
        for a,b in product((0,1),repeat=2):
            assert test.solve({2:0,u:a,u+1:b})
        assert not test.solve({2:1,u:0,u+1:1})


if __name__=="__main__":
    opposite()
    for negative in (False,True):
        compare(4,0,negative)
        compare(5,1,negative,True)
    compare(8,8,False)
