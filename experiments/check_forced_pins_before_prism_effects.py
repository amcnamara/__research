"""Give all forced values to the earlier readers on the affirmative source."""
from types import SimpleNamespace

from branching_on_components_of_a_received_signed_prism_guard import components

from check_visible_binary_effects_in_prism_guards import (
    BinaryExtension, budget, closure, excess, joined, propagated_cost)


def first(k):
    m = k+5
    n,rows,_ = joined(k,m,False)
    forced = {3:1,6*k+10:1,6*k+11:1,6*k+12:1}
    remaining = closure(rows,forced)
    try:
        BinaryExtension(SimpleNamespace(n=n,clauses=remaining))
    except ValueError as err:
        assert "no successful joint branch" in str(err)
    else:
        raise AssertionError("earlier reader succeeded")
    e = excess(remaining)
    p,x = min((propagated_cost(remaining,x),x) for x in range(1,n+1) if x not in forced)
    print("forced values, minimum, name, budget",k,forced,p,x,budget(e),flush=True)
    assert p>=budget(e)


def protected(k):
    m = k+5
    n,rows,binary = joined(k,m,False)
    # A single disclosure in a private triangle of bank zero at i=1,j=2.
    # Also give all bits of the affected cell, both special cells,
    # and every primary outside the protected set at its designated value.
    kept = [t for t in range(2*k) if t not in (0,1,k)]
    cells = list(range(3,m))
    offset = 6*k+9*m
    pins = {3*t+u:1 for t in (0,1,k) for u in (1,2,3)}
    for j in range(3):
        pins.update({6*k+9*j+a+1:int(a<3) for a in range(9)})
        for t in range(2*k):
            pins.update({offset+4*(m*t+j)+a:0 for a in (1,2,3,4)})
    z = closure(rows,pins)
    e = excess(rows)
    a = (m-4)*(27+14*(k-2)-7)
    b = (m-4)*6*(k-2)
    assert budget(a)+budget(b)>budget(e)
    root = max(components(z),key=excess)
    names = {abs(t) for c in root for t in c}
    short = components(tuple(c for c in root if len(c)<=2))
    supports = [set(abs(x) for c in part for x in c) for part in short]
    for r in range(2):
        positions = {3*t+1 for t in kept if t//k==r}
        assert any(positions<=s for s in supports)
        assert 2**len(positions)>sum(map(len,root))
    assert all(3*t+3 in names for t in kept)
    assert all(6*k+9*j+1 in names for j in cells)
    for x in (9,3*k+6,7,6*k+28,offset+4*(m*2+3)+1,offset+13):
        child = []
        for s in (0,1):
            branch = closure(root,{x:s})
            child.append(max(map(excess,components(branch))))
        assert max(child)>=a and min(child)>=b
        print("position and largest child sizes",x,child,flush=True)
    print("protected names, disclosed names, excess, remaining, lower bounds",
          len(names),len(pins),e,excess(root),a,b,flush=True)


if __name__=="__main__":
    first(3)
    first(4)
    protected(96)
