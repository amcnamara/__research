"""Independent selector projections, arbitrary release prefixes and received tests."""
from itertools import product,combinations
from types import SimpleNamespace

from a_common_horn_orientation_on_many_prism_selectors import Interior,parts,hit
from check_horn_search_across_many_prism_selectors import learn
from private_release_cells_at_the_prism_marker import (
    First,HornExtension,OrderedExtension,OrderedPair,bank,binary_cells,branch_measure,
    budget,cell,excess,forward,ok,projection,propagated_cost,scramble,simple,truth)


def all_tables():
    allowed = 0
    for r in range(4):
        bits = tuple(product((0,1),repeat=r))
        names = tuple(range(1,1+r))
        for mask in range(1<<len(bits)):
            relation = {x for i,x in enumerate(bits) if (mask>>i)&1}
            try:
                clauses = projection(names,relation)
            except ValueError as exc:
                assert "loses information" in str(exc)
                assert any(tuple(int(a+b+c>=2) for a,b,c in zip(*triple)) not in relation
                           for triple in combinations(relation,3))
            else:
                allowed += 1
                assert {w for w in bits if clauses is not None and
                        all(ok(c,w) for c in clauses)}==relation
    print("binary closures among 278 relations",allowed,flush=True)


def active(n,edges):
    size,rows = bank(n,edges)
    assert len(set(frozenset(map(abs,c)) for c in rows))==len(rows)
    assert all(len(c)==len(set(map(abs,c))) for c in rows)
    assert {t for c in rows for t in c}==set(range(1,1+size))|set(range(-size,0))
    return size,rows


def early(rule,pins,cap):
    # Grant exact decisions at all private pins when the touched ends are few.
    wanted = set()
    for piece in rule.blocks:
        if pins.keys() & piece.local.keys():
            wanted.update(piece.ends)
    missing = tuple(sorted(wanted-pins.keys()))
    if (1<<len(missing))>cap:
        raise ValueError("too many unresolved touching selectors")
    for vals in product((0,1),repeat=len(missing)):
        fixed = pins|dict(zip(missing,vals))
        base = rule.ordered({x:v for x,v in fixed.items() if x in rule.names})
        if base is None:
            continue
        word = rule.ordered(fixed|{x:base[x] for x in rule.names})
        if word is not None:
            return word


def square(n):
    return tuple(tuple(i*s for i,s in zip(triple,sign))
                 for triple in combinations(range(1,n+1),3)
                 for sign in product((1,-1),repeat=3))


def extended(n):
    return square(n)+tuple(tuple(-((i+j)%(2*n)+1) for j in range(3)) for i in range(n,2*n))


def release_truth():
    W = truth(9,cell(),0)
    rows = tuple(tuple(sum((a or d or (w&1)) and (not d or w&3!=3) and bool(b or w>>3&3)
                           and bool(c or w>>6&3) for w in W)
                       for a,b,c in product((0,1),repeat=3)) for d in range(2))
    assert rows==((0,9,9,21,11,25,25,42),(11,18,18,25)*2)
    print("weights by release bit",rows,flush=True)
    size,clauses = active(3,square(3))
    prior = HornExtension(SimpleNamespace(n=size,clauses=clauses))
    assert prior.extension() is not None and prior.extension((0,)*8) is None
    print("eight-cell previous success",type(prior.parts[0][1]).__name__,flush=True)
    size,clauses = active(6,extended(3))
    t = OrderedExtension(SimpleNamespace(n=size,clauses=clauses))
    assert t.order[:6]==tuple(range(12,18))
    rule = t.parts[0][1]
    assert isinstance(rule,First) and rule.rules==[[]]*11
    valid = 0
    for pattern in product((0,1),repeat=8):
        pins = dict(enumerate(pattern,1))
        expected = {x for x in product((0,1),repeat=3) if
                    all(b or ok(c,x) for b,c in zip(pattern,square(3)))}
        word = early(rule,pins,8)
        assert bool(word)==bool(expected)
        if word:
            valid += 1
            assert tuple(word[i] for i in range(12,15)) in expected
            assert all(hit(c,word) for c in clauses) and all(word[x]==b for x,b in pins.items())
    assert valid==255 and t.extension() is not None
    print("private prefixes",valid,256-valid,flush=True)


def reset():
    for positive in (True,False):
        n,rows = binary_cells(positive)
        current = OrderedExtension(SimpleNamespace(n=n,clauses=rows))
        rule = current.parts[0][1]
        assert isinstance(rule,First) and all(len(r)==1 for r in rule.rules)
        assert bool(current.extension())==positive
        short,bags = parts(rows,rule.names)
        sites = [Interior(bag,rule.names) for bag in bags]
        for high in (0,1):
            code,changes,log = learn(rule.names,short,sites,{},True,start=dict.fromkeys(rule.names,high))
            assert code==("solved" if positive else "decline")
            print("sign, high, clauses, adaptive",positive,high,rule.rules,code,changes,log,flush=True)


def growing(n,edges,*,receive=True):
    size,rows = active(n,edges)
    scored = range(1,size+1) if n<=7 and len(edges)<=12 else range(1,len(edges)+n+4)
    price = min(propagated_cost(rows,x) for x in scored)
    budget_now = budget(excess(rows))
    assert price>=budget_now
    if receive:
        signed,labels = scramble(size,rows)
        rec = forward(size,signed,n%2==0)
        reader = OrderedPair(rec)
        found = reader.other
        assert isinstance(found,OrderedExtension)
        word = next(found.inputs())
        original = tuple(word[abs(i)-1]^(i<0) for i in labels[1:])
        assert all(ok(c,original) for c in rows)
        lifted = reader.g.lift(reader.g.complete(word))
        assert (rec.marker in lifted)^rec.inverted
        assert all(len({rec.triples[i][j] for i in lifted})==len(rec.triples)//3 for j in range(3))
        print("service labels, older budget",len(rec.triples),branch_measure(rec),flush=True)
    else:
        found = OrderedExtension(SimpleNamespace(n=size,clauses=rows))
        assert found.extension() is not None
    rule = found.parts[0][1]
    assert isinstance(rule,First) and len(rule.blocks)==len(edges) and not any(rule.rules)
    print("selectors, cells, names, clauses, price, budget",
          n,len(edges),size,len(rows),price,budget_now,flush=True)


if __name__=="__main__":
    all_tables()
    release_truth()
    reset()
    growing(6,extended(3))
    growing(6,simple(6))
    growing(8,extended(4),receive=False)
