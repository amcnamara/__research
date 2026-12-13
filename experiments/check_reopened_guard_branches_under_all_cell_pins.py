"""Check actual deletion forests at all 8 * 3^9 cell restrictions."""
from itertools import combinations,product
from random import Random

from check_two_selector_boundaries_in_a_prism_guard import cell,truth
from reusing_a_prism_guard_forest_after_deleting_rows import DeletionForest


def check():
    core = cell()
    words = truth(9,core,0)
    extra = ((1,2),(4,5),(7,8))
    forest = DeletionForest(core+extra)
    masks = tuple(product((0,1),repeat=3))
    letters = [set(range(len(core)))|{len(core)+j for j,x in enumerate(key) if not x}
               for key in masks]
    weights = {}
    for w in words:
        weights[w] = {key for key in masks if all(b or w>>(3*i)&3 for i,b in enumerate(key))}
    assert [sum(key in weights[w] for w in words) for key in masks]==[0,11,11,25,11,25,25,42]
    found = reopened = 0
    for pin in product((0,1,2),repeat=9):
        p = {i:x for i,x in enumerate(pin,1) if x<2}
        expected = set()
        for w in words:
            if all(w>>(i-1)&1==b for i,b in p.items()):
                expected.update(weights[w])
        found += len(expected)
        reopened += bool(expected)
        for key,live in zip(masks,letters):
            assignment = forest.solve(live,p)
            assert bool(assignment)==(key in expected)
            if assignment:
                x = sum(v<<(i-1) for i,v in assignment.items())
                assert x in words and key in weights[x]
        high = {(1-a,1-b,c) for a,b,c in expected}
        assert all(tuple(x&y for x,y in zip(a,b)) in high for a,b in combinations(high,2))
    print("anchored ORs, live, reopened",8*3**9,found,reopened,flush=True)


def interrupted():
    core = cell()
    all_rows = core+((1,),(-1,))
    f = DeletionForest(all_rows)
    assert f.nodes[0][0]==1 and all(b for b,_ in f.nodes[0][1])
    assert f.solve(set(range(29)),{}) is None
    for i in (0,1):
        assert f.solve(set(range(27))|{27+i},{})[1]==1-i
    # Include a duplicate, a genuinely empty row and deletions in the core.
    rows = all_rows+((),core[0])
    d = DeletionForest(rows)
    rng = Random(31746)
    masks = [{j for j,c in enumerate(rows) if any((x>>(abs(t)-1)&1)==(t>0) for t in c)}
             for x in range(512)]
    accepted = 0
    for _ in range(2000):
        use = {i for i in range(len(rows)) if rng.getrandbits(1)}
        pins = {i:rng.getrandbits(1) for i in range(1,10) if rng.getrandbits(1)}
        exists = any(use<=hits and all(x>>(i-1)&1==b for i,b in pins.items())
                     for x,hits in enumerate(masks))
        assert bool(d.solve(use,pins))==exists
        accepted += exists
    print("opposed units, split count, random successes",f.splits,accepted,flush=True)


if __name__=="__main__":
    interrupted()
    check()
