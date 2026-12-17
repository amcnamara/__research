"""Recover the uniform query, never the SAT word, from fixed named lists."""
from collections import Counter
from itertools import combinations, product
from math import comb


def colors(q):
    # Maximum strength-two binary array, with each column's first bit 1.
    return [1+sum(1<<j for j in x)
            for x in combinations(range(1,q),q//2-1)]


def peel(rows):
    used = {abs(x) for row in rows for x in row}
    assert all(len(set(map(abs,row)))==3 for row in rows)
    groups = []
    probed = set()
    plan = []
    for k in (3,2):
        # Pick disjoint triples first, then pairs outside that packing.
        disjoint = set()
        group = []
        for i,row in enumerate(rows):
            block = [abs(x) for x in row if abs(x) not in probed]
            if len(block)==k and disjoint.isdisjoint(block):
                group.append((i,block))
                disjoint.update(block)
        start = len(plan)
        for v in range((1<<k)-1):
            t = {x:(v>>j)&1 for _,block in group for j,x in enumerate(block)}
            for sign in range(4-k):
                plan.append({**t,**{a:sign for a in probed}})
        groups.append((start,len(plan),group))
        probed.update(disjoint)

    edges = {}
    graph = {x:set() for x in probed}
    for i,row in enumerate(rows):
        left = set(map(abs,row))-probed
        if not left:
            continue
        x, = left
        if x not in edges:
            a,b = sorted(set(map(abs,row))-{x})
            edges[x] = i
            graph[a].add(b)
            graph[b].add(a)
    assert len(edges)+len(probed)==len(used)
    # Smallest-last coloring without any satisfiability tests.
    order = []
    done = set()
    while len(done)<len(graph):
        x = min(set(graph)-done,key=lambda j:(len(graph[j]-done),j))
        order.append(x)
        done.add(x)
    palette = {}
    for x in reversed(order):
        taken = {palette[y] for y in graph[x] if y in palette}
        palette[x] = min(set(range(len(taken)+1))-taken)
    size = 1+max(palette.values())
    assert comb(size,2)<=len(edges) or size==1
    q = 4
    while comb(q-1,q//2-1)<size:
        q += 1
    code = colors(q)
    for j in range(q):
        plan.append({x:(code[r]>>j)&1 for x,r in palette.items()})
    groups.append((13,13+q,[(i,[x]) for x,i in edges.items()]))
    return groups,plan,size


def packing():
    # Two triples, one pair and a five-anchor clique. Each positive
    # leaf has its private clause and is forced to one.
    rows = [tuple((-i if r>>(i-1)&1 else i) for i in (1,2,3)) for r in range(1,8)]
    rows += [tuple(3+i if i>0 else i-3 for i in row) for row in rows]
    rows += [(1,7*a,8*b) for a,b in product((1,-1),repeat=2) if (a,b)!=(1,1)]
    rows += [(a,b,9+j) for j,(a,b) in enumerate(combinations((1,2,3,4,7),2))]
    groups,panel,size = peel(rows)
    assert size==5 and len(panel)==19 and [len(g) for _,_,g in groups]==[2,1,10]
    assumed = [[] for _ in range(18)]
    fixed = set()
    # Validate on every restriction to the three literal positions.
    # At a reached step, compare the actual named row after every
    # translation in this layer and the known earlier positions.
    count = 0
    for start,end,group in groups:
        for i,block in group:
            row = rows[i]
            seen = {}
            assert set(map(abs,row))-fixed==set(block)
            for bits in product((0,1),repeat=3):
                triple = dict(zip(map(abs,row),bits,strict=True))
                reports = tuple(all(triple[abs(x)]^t.get(abs(x),0)==(x<0)
                                    for x in row) for t in panel[start:end])
                earlier = tuple(triple[a] for a in sorted(set(triple)-set(block)))
                new = tuple(triple[a] for a in block)
                assert seen.setdefault((reports,earlier),new)==new
                count += 1
            fixed.update(block)
            for name in block:
                assumed[name-1].append((i,start,end))
    assert fixed==set(range(1,19)) and all(len(s)==1 for s in assumed)
    print('rows,colors,lists,local',len(rows),size,len(panel),count)


def missed():
    # Four anchors. Normalize each offset column to initial 0 by
    # absorbing the complement into the independent uniform word.
    for q in (3,4,5):
        full = (1<<q)-1
        survive = Counter()
        for cols in product(range(0,full+1,2),repeat=4):
            ok = 0
            for x in range(16):
                hits = [a if x>>j&1 else full^a for j,a in enumerate(cols)]
                ok += all(a&b for a,b in combinations(hits,2))
            survive[ok] += 1
        assert (max(survive),survive[max(survive)])=={3:(4,60),4:(9,96),5:(16,120)}[q]
        assert (max(survive)==16)==(len(colors(q))>=4)
        print('fixed on four',q,max(survive),survive[max(survive)],sum(survive.values()))


def feedback():
    # The first list gives all relative anchor bits from the equality
    # clauses. Partition into at most 2^(q-1) classes, refining those bits.
    tests = 0
    for q in (2,3,4):
        capacity = 1<<(q-1)
        for d in range(2,11):
            menus = set()
            fixed = tuple(i%capacity for i in range(d))
            accepted = 0
            for x in range(1<<d):
                bits = [x>>i&1 for i in range(d)]
                accepted += all(fixed[i]!=fixed[j] or bits[i]==bits[j]
                                for i,j in combinations(range(d),2))
                if d<=capacity:
                    cols = fixed
                else:
                    rest = bits[capacity-2:]
                    tail = [capacity-2+(a^rest[0]) for a in rest]
                    if q==2 and not any(tail):
                        tail[-1] = 1
                    cols = (*range(capacity-2),*tail)
                assert 2<=len(set(cols))<=capacity
                menus.add(cols)
                stack = [[bits[i] for i in range(d)]]
                for j in range(q-1):
                    stack.append([bits[i]^(cols[i]>>j&1) for i in range(d)])
                for i,j in combinations(range(d),2):
                    assert any(y[i]==y[j] for y in stack)
                    if cols[i]!=cols[j]:
                        assert any(y[i]!=y[j] for y in stack)
                tests += 1
            assert accepted==1<<min(d,capacity)
            assert (len(menus)-1).bit_length()==(d-capacity+1 if d>capacity else 0)
    print('anchor words checked',tests)


if __name__=='__main__':
    packing()
    missed()
    feedback()
