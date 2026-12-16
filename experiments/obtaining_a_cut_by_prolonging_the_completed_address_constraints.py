"""Numbered ternary reader. No order, address basis or candidate supplied."""
from dataclasses import dataclass
from itertools import combinations_with_replacement

from choosing_two_public_cells_after_shared_products_cancel import (
    implications, expressions, product, insert,
)
from prolonging_quadratic_tests_on_the_public_address import prolong
from filtering_the_public_prefix_before_choosing_its_difference import impose, solve
from removing_hidden_products_and_periods_of_the_public_diagonal import (
    separate, chart, Observations, make, weighted, packed, Cut,
)


def eliminate(n,H,active):
    """The reduced products are linear in signed name readings if all
    second-multiplication outputs are available via the late XOR rows.
    Regardless, return every linear dependence among the reduced columns.
    """
    spans,P = implications(H)
    for _ in range(n+1):
        F = expressions(n,spans)
        def read(v):
            return F[abs(v)] ^ ({0} if v<0 else set())
        equations = {}
        for z,x,y in P:
            insert(equations,product(n,read(x),read(y))^read(z))
        old = len(spans)
        for k,line in equations.items():
            if k<=n:
                insert(spans,line)
        if len(spans)==old:
            break
    else:
        raise ValueError
    D = [0]+list(active)
    pivots = {}
    relations = []
    counts = []
    for i,j in combinations_with_replacement(range(len(D)),2):
        if i==j and i>0:
            continue
        x = product(n,read(D[i]),read(D[j]))
        y = set()
        while x:
            t = max(x)
            if t in equations:
                x ^= equations[t]
            else:
                y.add(t)
                x.remove(t)
        counts.append(sum(t>n for t in y))
        mask = {(i,j)}
        while y:
            t = max(y)
            if t not in pivots:
                pivots[t] = y,mask
                break
            s,w = pivots[t]
            y ^= s
            mask ^= w
        if not y:
            relations.append(tuple(sorted(mask)))
    return relations,counts


@dataclass
class Projection:
    loops: tuple
    active: tuple
    rels: list
    unresolved: int
    trace: list
    words: list | None
    changes: set | None


def read(n,H,limit=None):
    info = separate(n,H)
    if not info:
        return
    d,sites,active = info
    if len(active)!=d or d<4 or d>2*n.bit_length()**2 or d&(d-1):
        return
    _,index = chart(n,H)
    loops = tuple(index[j,j] for j in range(d))
    obs = Observations(n,H,sites)
    A = tuple(sorted(active))
    rels,counts = eliminate(n,H,A)
    trace,words = prolong(d,rels,n**3 if limit is None else limit)
    changes = None
    if words is not None:
        slots = [obs.test.sites.index(t) for t in A]
        obs.test.rows = {}
        changes = set()
        for y in words:
            z = sum(((y>>i)&1)<<j for i,j in enumerate(slots))
            pair = obs.pair(z)
            if not pair:
                raise ValueError
            changes.add(packed(pair[0]^pair[1],loops))
    return Projection(loops,A,rels,sum(x>0 for x in counts),trace,words,changes)


def perfect(loops,changes):
    pivots = {}
    try:
        for v in changes-{0}:
            impose(pivots,v,1)
    except ValueError:
        return
    z = solve(pivots,0)
    return Cut(sum(1<<(t-1) for j,t in enumerate(loops) if z>>j&1),(),0)


def chooser(n,H,bits):
    try:
        P = read(n,H)
        if P and P.changes:
            cut = perfect(P.loops,P.changes)
            if cut:
                return cut
            terms = weighted(P.changes-{0})
            if terms:
                return make(n,P.loops,terms,bits)
    except (ValueError,AssertionError,KeyError,IndexError,ZeroDivisionError):
        pass
    return Cut(bits(n),(),0)
