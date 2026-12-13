"""Independent truth sets, duplicate boundaries, unary boundaries and empty tables."""
from itertools import combinations,product

from check_two_selector_boundaries_in_a_prism_guard import TwoEnds,cell,truth


def all_pins():
    # Two different local factors use the same pair of endpoints.
    # Names 4,5 meet only selector 1. The final factor has no boundary.
    short = [(-1,2),(-2,-3)]
    rows = short+[(1,4,5),(-1,-4,5),(1,-3,6),(-1,3,7),(8,9,10)]
    test = TwoEnds(rows)
    assert sorted(p.ends for p in test.pieces)==[(),(1,),(1,3),(1,3)]
    n = 10
    words = [x for x in product((0,1),repeat=n)
             if all(any(x[abs(t)-1]==(t>0) for t in c) for c in rows)]
    assert words
    live = dead = 0
    # Generate every successful partial assignment by erasing coordinates.
    masks = set()
    for x in words:
        for keep in range(1<<n):
            masks.add(tuple(t if keep>>i&1 else 2 for i,t in enumerate(x)))
    for key in product((0,1,2),repeat=n):
        pins = {i:t for i,t in enumerate(key,1) if t!=2}
        word = test.solve(pins)
        assert bool(word)==(key in masks)
        if word:
            assert all(word[x]==b for x,b in pins.items())
            assert all(any(word[abs(t)]==(t>0) for t in c) for c in rows)
            live += 1
        else:
            dead += 1
    assert test.project({8:0,9:0,10:0}) is None
    print("solutions and conditional tests",len(words),live,dead,flush=True)


def three():
    # Any two of the three selector positions can take arbitrary values.
    words = truth(9,cell(),0)
    weights = {}
    for selectors in product((0,1),repeat=3):
        weights[selectors] = sum(all(b or w>>(3*i)&3 for i,b in enumerate(selectors)) for w in words)
    assert {x for x,z in weights.items() if not z}=={(0,0,0)}
    assert all(len({(x[i],x[j]) for x,z in weights.items() if z})==4
               for i,j in combinations(range(3),2))
    assert min(w for w in weights.values() if w)>1
    print("third selector",list(weights.values()),flush=True)


if __name__=="__main__":
    all_pins()
    three()
