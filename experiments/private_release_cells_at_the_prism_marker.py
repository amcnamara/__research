"""A private release makes each unpinned projection universal or binary."""
from itertools import combinations,product
from math import prod
from types import SimpleNamespace

from check_two_selector_boundaries_in_a_prism_guard import (
    branch_measure,budget,cell,excess,forward,propagated_cost,scramble,truth)
from choosing_the_selectors_before_private_prism_guard_pins import (
    HornExtension,HornPair,OrderedExtension,OrderedPair,First,projection)


def bank(n,edges):
    # Recovering pins in input order encounters the private releases first.
    m = len(edges)
    z = m+n+1
    rows = [(z,m+x) for x in range(1,n+1)]+[(-z,z+1),(-z-1,z+2),(-z-2,z)]
    for j,(a,b,c) in enumerate(edges):
        assert len(set((abs(a),abs(b),abs(c))))==3
        a,b,c = (t+m if t>0 else t-m for t in (a,b,c))
        base = z+2+j*9
        A,B,C = base+1,base+4,base+7
        rows.extend(tuple((1 if x>0 else -1)*(base+abs(x)) for x in row) for row in cell())
        d = j+1
        rows.extend(((a,A,d),(-d,-A,-A-1),(b,B,B+1),(c,C,C+1)))
    return z+2+9*m,tuple(rows)


def simple(n):
    edges = [(1,2,3)]
    edges.extend(tuple(-((j+i)%n+1) for i in range(3)) for j in range(n))
    return tuple(edges)


def binary_cells(accept):
    # A first-pair requirement and a redundant fourth gate chosen
    # on a different signed tail induce (a or b) independently of c.
    rows = [(4,i) for i in (1,2,3)]+[(-4,5),(-5,6),(-6,4)]
    for j,(a,b,c) in enumerate(((1,2,3),(-1,-2,3),(-1,2,-3),(1,-2,-3))):
        base = 6+9*j
        rows.extend(tuple((1 if x>0 else -1)*(base+abs(x)) for x in row) for row in cell())
        A,B,C = base+1,base+4,base+7
        rows.extend(((a,A,A+1),(-b if accept and j==0 else b,B,B+1),(c,C,C+1),
                     (a,C,C+2)))
    return 42,tuple(rows)


def small(kind):
    if kind=="release":
        n,rows = bank(3,((1,2,3),(-1,-2,-3)))
    else:
        assert kind in ("absent","present")
        n,rows = binary_cells(kind=="present")
    return n,rows


def ok(c,w):
    return any(w[abs(v)-1]==(v>0) for v in c)


def canonical(kind):
    n,rows = small(kind)
    words = [tuple((w>>j)&1 for j in range(9)) for w in truth(9,cell(),0)]
    offset = 2 if kind=="release" else 0
    fibers = {}
    for sel in product((0,1),repeat=6):
        for early in product((0,1),repeat=offset):
            prefix = early+sel
            if not all(ok(c,prefix) for c in rows[:6]):
                continue
            blocks = []
            for j in range((n-6-offset)//9):
                here = rows[6+31*j:6+31*(j+1)]
                blocks.append(tuple(w for w in words if all(
                    ok(c,prefix+(0,)*(9*j)+w) for c in here)))
            if all(blocks):
                fibers[prefix] = blocks
    return fibers


def total(kind):
    return sum(prod(map(len,blocks)) for blocks in canonical(kind).values())


if __name__=="__main__":
    for kind in ("release","absent","present"):
        n,rows = small(kind)
        rec = forward(n,rows,kind=="absent")
        d = OrderedPair(rec).other
        assert isinstance(d,OrderedExtension)
        assert isinstance(d.parts[0][1],First)
        print(kind,len(rec.triples),branch_measure(rec),d.order[:6],total(kind),flush=True)
