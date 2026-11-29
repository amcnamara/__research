"""Literal quartet tests for the codegree-two reduction from graph 3-coloring."""

from collections import Counter, defaultdict
from itertools import combinations,product

from check_four_lift_pair_propagation import pairings, valid_partition
from check_matching_errors_in_four_lift_quartets import native_scores
from matching_errors_in_four_lift_quartets import ReceivedFourLift
from three_coloring_in_anonymous_four_row_charts import (
    COLOR_STATES, ID2, ColoringCharts, kernel_projection, projection)


def shifts_table(size):
    sites = range(size)
    matchings = []
    for pairs in pairings(list(sites)):
        partner = {a:b for pair in pairs for a,b in (pair,pair[::-1])}
        matchings.append(tuple(partner[x] for x in sites))
    scopes = {(x,y,x^y) for x,y in product(sites,repeat=2)}
    valid = set()
    checked = 0
    for A in matchings:
        for B in matchings:
            checked += 1
            if any((A[x],B[y],z) not in scopes for x,y,z in scopes):
                continue
            for C in matchings:
                checked += 1
                if all((A[x],y,C[z]) in scopes and (x,B[y],C[z]) in scopes for x,y,z in scopes):
                    assert all(A[x]==B[x]==C[x]==x^A[0] for x in sites)
                    valid.add(A[0])
    assert valid==set(sites)-{0}
    return checked


def projection_truth(sizes,maps):
    offsets = (0,sizes[0],sum(sizes[:2]))
    sites = list(product(*(range(n) for n in sizes)))
    rows = [tuple(v+i for v,i in zip(t,offsets)) for t in sites
            if not (projection(maps[0],t[0])^projection(maps[1],t[1])^projection(maps[2],t[2]))]
    passing = set()
    for h in product(*(range(1,n) for n in sizes)):
        pairs = [(start+x,start+(x^s)) for start,n,s in zip(offsets,sizes,h)
                 for x in range(n) if x<(x^s)]
        ok = valid_partition(rows,pairs)
        a,b,c = (projection(f,x) for f,x in zip(maps,h))
        assert ok==(a==b==c!=0)
        if ok:
            passing.add(h)
    return passing


def all_local_tables():
    allowed = set(range(1,8))
    checked = 0
    for h in (1,2,4,6):
        success = projection_truth((8,4,4),(kernel_projection(h),ID2,ID2))
        allowed &= {x for x,_,_ in success}
        assert all(sum(s[0]==x for s in success)<=1 for x in range(1,8))
        checked += 7*3*3
    assert allowed==set(COLOR_STATES)
    contacts = {}
    for color,mask in ((1,4),(2,2),(3,6)):
        for bit in (2,4):
            success = projection_truth((8,8,4),((1,mask),(1,bit),ID2))
            contacts[color,bit] = {(u,e) for u,e,_ in success}
            assert len(contacts[color,bit])==len(success)
            checked += 7*7*3
    relations = Counter()
    for u,v in product(allowed,repeat=2):
        for shifts in product(allowed,repeat=3):
            if all((u,h) in contacts[c,2] and (v,h) in contacts[c,4]
                   for c,h in enumerate(shifts,1)):
                relations[u>>1,v>>1] += 1
    assert relations=={(a,b):1 for a,b in product(range(1,4),repeat=2) if a!=b}
    return checked,relations


def macro_neighbors(compiled):
    neighbors = defaultdict(set)
    codegree = Counter()
    for row in compiled.rows:
        for x,y in combinations(row,2):
            neighbors[x].add(y)
            neighbors[y].add(x)
            codegree[min(x,y),max(x,y)] += 1
    classes = defaultdict(set)
    for x,others in neighbors.items():
        classes[frozenset(others)].add(x)
    expected = {frozenset(shore) for module in compiled.modules for shore in module}
    assert expected=={frozenset(cls) for cls in classes.values()}
    assert max(codegree.values())<=2 and len(compiled.rows)==len(set(compiled.rows))
    return max(codegree.values())


def whole_graphs(relations):
    literal = native = physical_sites = comparisons = 0
    full_cases = [(3,[(0,1),(1,2),(0,2)]),(4,list(combinations(range(4),2))),
                  (5,[(i,(i+1)%5) for i in range(5)]),
                  (4,[(0,1),(1,2),(2,3),(3,0)])]
    for n,edges in full_cases:
        compiled = ColoringCharts(n,edges)
        assert macro_neighbors(compiled)==2
        names = compiled.next_name-1
        physical_sites += names
        literal += len(compiled.rows)
        count = 0
        for colors in product(range(1,4),repeat=n):
            chart_count = all((colors[a],colors[b]) in relations for a,b in edges)
            expected = all(colors[a]!=colors[b] for a,b in edges)
            comparisons += 1
            assert chart_count==expected
            if not expected:
                continue
            pairs = compiled.extending_chart(colors)
            assert compiled.decode(pairs)==list(colors)
            assert valid_partition(compiled.rows,pairs)
            if not count:
                received = ReceivedFourLift(compiled.rows,pairs)
                word = dict.fromkeys(received.names,1)
                assert received.evaluate((1<<len(word))-1)[0]==0
                for decorated in (False,True):
                    size,loss = native_scores(received,word,decorated)
                    assert not loss
                    native += size
            count += 1
        if n==4 and len(edges)==6:
            assert count==0
        else:
            assert count>0
    return comparisons,physical_sites,literal,native


def main():
    checked,relations = all_local_tables()
    print("Internal pairing choices on four and eight coordinates",shifts_table(4),shifts_table(8))
    print("Full printed interface tests, ordered color pairs",checked,len(relations))
    print("Graph color words, raw sites, ordinary scopes and scored native rows",whole_graphs(relations))


if __name__=="__main__":
    main()
