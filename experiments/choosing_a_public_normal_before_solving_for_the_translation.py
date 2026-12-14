"""Try only the hyperplane normal when actual translations are hard to obtain.

After an uncertified restriction a negative result is local to that branch.
No global contradiction is reported on the strength of a guessed normal.
"""
from finding_a_public_retraction_from_an_enlarged_space_of_forms import (
    acquire,atoms,degree,evaluate,extensions,low,move,restrict,terminal)


def normals(n,R):
    return sorted({tuple(sorted(g)) for Q,_ in extensions(n,R)
                   for g,_ in atoms(n,R,Q)})


def solve(n,F,*,power=0,allowance=2,last=1):
    """Budget (n+1)^power, shared among distinct normals at each stuck node."""
    original = tuple(map(frozenset,F))
    if min(n,power,last)<0 or any(t<0 or t.bit_length()>n or t.bit_count()>2
                                   for f in original for t in f):
        raise ValueError("nonnegative bounds and Boolean quadratics required")
    stack = [(n,original,(n+1)**power,[],[])]
    branched = False
    tested = 0
    while stack:
        d,rows,budget,lifts,trace = stack.pop()
        tested += 1
        R = low(d,rows,allowance)
        if {0} in R:
            continue
        pins = [f for f in R if degree(f)==1]
        if pins:
            trial = ("affine",d,len(pins))
        elif len(R)<=last:
            x = terminal(d,R)
            if x is None:
                continue
            for back in reversed(lifts):
                x = back(x)
            if any(evaluate(f,x) for f in original):
                raise ArithmeticError("incorrect primary solution")
            return "verified",x,tested,trace+[("terminal",d,len(R))]
        else:
            g,trial = move(d,R,last)
            if g is None:
                choices = normals(d,R)
                branched = True
                if not choices or len(choices)>budget:
                    continue
                share = budget//len(choices)
                for f in reversed(choices):
                    view = restrict(d,R,[set(f)])
                    if view is None:
                        continue
                    k,G,lift = view
                    assert k<d
                    label = ("normal",d,len(choices),sum(f),int(0 in f))
                    stack.append((k,G,share,lifts+[lift],trace+[label]))
                continue
            pins = [g]
            trial += (sum(g),int(0 in g))
        view = restrict(d,R,pins)
        if view is not None:
            k,G,lift = view
            assert k<d
            stack.append((k,G,budget,lifts+[lift],trace+[trial]))
    return ("outside" if branched else "empty"),None,tested,[]


def read(rows,**kw):
    rows = tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,0,[]
    parsed = acquire(rows)
    if parsed is None:
        return "outside",None,0,[]
    n,F,expand,_,_ = parsed
    status,x,work,trace = solve(n,F,**kw)
    if status!="verified":
        return status,None,work,trace
    word = expand(x)
    assert set(word)=={abs(l) for c in rows for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)
    return status,word,work,trace
