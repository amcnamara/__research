"""Test acquired two-selector boundaries, including erased private bits."""
from itertools import combinations,product
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import excess
from branching_on_visible_binary_effects_in_prism_guards import EffectExtension,EffectPair
from check_few_assignments_of_a_binary_prism_component import (
    branch_measure,budget,cell,clean,forward,propagated_cost,scramble,settings,truth)
from refuting_a_prism_switch_with_two_residual_bits import UnitTest
from two_selector_boundaries_in_a_numbered_prism_guard import (
    BoundaryExtension,BoundaryPair,TwoEnds)


def triangle(negative):
    binary = ((1,4),(2,4),(3,4),(-4,5),(-5,6),(-6,4))
    rows = list(binary)
    n = 6+27
    for j,(x,y) in enumerate(((1,2),(2,3),(1,3))):
        a = 6+9*j+1
        rows.extend(tuple((1 if t>0 else -1)*(6+abs(t)) for t in row) for row in cell(j))
        opposite = not negative and j==2
        rows.extend([(x,y,a),(x,y,a+3),(x,y,a+6),(-x,-y,a+1),
                     (-x,-y,a+4),(-x,-y,-a-7 if opposite else a+7)])
        for t,p in ((-x,a+3),(-y,a+6)):
            u,v = n+1,n+2
            n += 2
            rows.extend(((t,-p,u),(t,-u,v),(t,-v,p)))
    return n,tuple(rows),binary


def grow(k,bad):
    assert k>=9 and k%3==0
    edges = [(x,y) for x,y in combinations(range(1,k+1),2) if y-x not in (1,k-1)]
    special = list(combinations((1,1+k//3,1+2*(k//3)),2))
    binary = tuple((x,x%k+1) for x in range(1,k+1))
    pairs = [(-x,-y) for x,y in edges]+special
    rows = list(binary)
    n = k+9*len(pairs)
    u,v = n+1,n+2
    for j,(x,y) in enumerate(pairs):
        a = k+9*j+1
        rows.extend(tuple((1 if t>0 else -1)*(k+abs(t)) for t in row) for row in cell(j))
        if (abs(x),abs(y)) in special:
            flip = not bad and (-x,-y)==special[1]
            rows.extend([(x,y,a),(x,y,a+3),(x,y,-a-6 if flip else a+6)])
        else:
            rows.append((x,y,a))
        if j==0:
            rows.extend(((x,-(a+3),u),(x,-u,v),(x,-v,a+3)))
    return n+2,tuple(rows),binary


def expanded(k,bad,r):
    # Link r copies on each chord with two oppositely guarded triangles.
    # Before conditioning every bridge is connected. Afterwards it attaches
    # only to one side, leaving one free bit and copying the other two.
    n,rows,binary = grow(k,bad)
    rows = list(rows)
    chords = [(a,b) for a,b in combinations(range(1,k+1),2) if b-a not in (1,k-1)]
    special = list(combinations((1,1+k//3,1+2*(k//3)),2))
    for j,(a,b) in enumerate(chords+special):
        x = b if b-a==k-2 else a
        old = k+9*j+4
        for _ in range(1,r):
            new = n+4
            rows.extend(tuple((1 if t>0 else -1)*(n+abs(t)) for t in c) for c in cell())
            u,v,w = n+10,n+11,n+12
            for s,z,t in ((-x,old,u),(x,new,v)):
                rows.extend(((s,-z,t),(s,-t,w),(s,-w,z)))
            n += 12
            old = new
    return n,tuple(rows),binary


def local_weights(k,bad,r):
    # Count by direct enumeration of selector words on the binary cycle.
    # For each word all base cells and all conditional triangles separate.
    n,rows,binary = grow(k,bad)
    cells = (n-k-2)//9
    corners = [[] for _ in range(cells)]
    for e in rows[len(binary):]:
        if abs(e[0])<=k and abs(e[1])<=k:
            corners[(abs(e[-1])-1-k)//9].append(e)
    table = truth(9,cell(),0)
    weights = {}
    patterns = set()
    for j,tests in enumerate(corners):
        ends = tuple(map(abs,tests[0][:2]))
        block = {}
        for u,v in product((0,1),repeat=2):
            values = dict(zip(ends,(u,v)))
            def holds(t,w):
                a = abs(t)
                bit = values[a] if a<=k else w>>((a-k-1)%9)&1
                return bit==(t>0)
            block[u,v] = sum(all(any(holds(t,w) for t in e) for e in tests) for w in table)
        weights[j] = ends,block
        patterns.add(tuple(block.values()))
    count = total = 0
    for bits in settings(binary):
        weight = 1 if bits[1] else 4
        for ends,block in weights.values():
            weight *= block[tuple(bits[v] for v in ends)]
        count += int(weight>0)
        total += weight
    return count,total*84**((r-1)*cells),sorted(patterns)


def envelope(k,r,bad):
    from collections import Counter
    from branching_on_visible_binary_effects_in_prism_guards import offer
    n,rows,binary = expanded(k,bad,r)
    assert len(set(frozenset(map(abs,e)) for e in rows))==len(rows)
    assert {t for e in rows for t in e}==set(range(1,n+1))|set(range(-n,0))
    stats = Counter()
    assert offer(rows,binary,stats) is None and stats["effect_price"]==1
    M = k*(k-3)//2+3
    assert excess(rows)==M*(33*r-5)+15
    limit = budget(excess(rows))
    assert stats["visited"]==(limit+M*r*budget(27)-1)//(M*r*budget(27))
    assert min(propagated_cost(rows,x) for x in range(1,k+1))>=limit
    # No binary assignment or local controller is supplied at acquisition.
    if k==9:
        g = rows[len(binary):]
        assert clean(n,binary,g,range(len(g)))==(binary,tuple(range(len(g))))
        assert min(propagated_cost(rows,x) for x in range(1,n+1))>=limit
    t = UnitTest(rows)
    rejected = [s for i in range(1,k+1) for s in (i,-i) if t.refute(s) is not None]
    print("width, copies, edit, names, clauses, budget, old stop, probe rejections",
          k,r,bad,n,len(rows),limit,stats,rejected,flush=True)
    if k==9:
        # Generate signed and permuted clauses and then the full labelled guard.
        signed,rename = scramble(n,rows)
        rec = forward(n,signed,bad)
        quota = branch_measure(rec)
        assert quota[0]>quota[1]
        print("labels and earlier pin budget",len(rec.triples),quota,flush=True)
        try:
            EffectPair(rec)
        except ValueError as err:
            assert "no affordable list" in str(err)
        else:
            raise AssertionError("prior bypass")
        pair = BoundaryPair(rec)
        d = pair.other
        part = d.parts[0][1]
        assert isinstance(part,TwoEnds)
        solve = lambda pins:d.solve({abs(rename[x]):b^(rename[x]<0) for x,b in pins.items()})
    else:
        # The failed old list is tested above. Here start from primary clauses.
        part = TwoEnds(rows)
        solve = part.solve
    assert len(part.pieces)==M and len(part.names)==k
    assert all(len(g.ends)==2 and len(g.tests)==4 for g in part.pieces)
    projected,tables = part.project({})
    assert len(projected)==k+5+int(bad)
    count,total,patterns = local_weights(k,bad,r)
    feasible = list(settings(projected))
    assert len(feasible)==count and bool(total)!=bad
    word = solve({})
    assert bool(word)!=bad
    print("parts, distinct projected cell weights, feasible selectors, count bits",
          M,patterns,count,total.bit_length(),flush=True)
    if bad:
        return
    if k==9:
        selected = pair.g.lift(pair.g.complete(word))
        assert (rec.marker in selected)^rec.inverted
        assert all(len({rec.triples[i][j] for i in selected})==len(rec.triples)//3 for j in range(3))
        assert all(any(word[abs(rename[abs(t)])-1]^int(rename[abs(t)]<0)==(t>0) for t in e)
                   for e in rows)
        assert solve({1:0}) is None
        assert solve({k+9*M+1:1,k+9*M+2:0}) is None
    else:
        assert all(any(word[abs(t)]==(t>0) for t in e) for e in rows)
        # The first bridge is controlled by site 1, which must be one.
        end = k+9*M+2
        assert all(solve({end+11:b}) for b in (0,1))
        assert solve({end+10:0,end+12:1}) is None


def compact(bad):
    n,rows,binary = triangle(bad)
    limit = budget(excess(rows))
    assert limit==min(propagated_cost(rows,i) for i in range(1,n+1))==27261
    assert sum(1 for bits in settings(binary))==9
    try:
        EffectExtension(SimpleNamespace(n=n,clauses=rows))
    except ValueError as err:
        assert "no affordable list" in str(err)
    else:
        raise AssertionError("prior bypass")
    d = BoundaryExtension(SimpleNamespace(n=n,clauses=rows))
    assert bool(d.solve({}))!=bad
    if not bad:
        # Every combination of both disappearing private pairs belongs.
        for w in product((0,1),repeat=4):
            word = d.solve(dict(zip(range(36,40),w)))
            assert word and word[:6]==(1,0,1,1,1,1)
        assert d.solve({34:1,35:0}) is None
        # Changing internal pins changes the relation, even for the same selectors.
        root = d.parts[0][1]
        assert root.project({34:1,35:0}) is not None
        assert len(root.project({34:1,35:0})[0])>len(root.project({})[0])
    print("compact",bad,n,limit,flush=True)


if __name__=="__main__":
    compact(False)
    compact(True)
    for neg in (False,True):
        envelope(9,1,neg)
    envelope(12,2,False)
