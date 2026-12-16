"""Compress the diagonal difference using actual exterior truth tables.

Only the signed clauses, the arity, a clock exponent and fair bits are
given to the chooser. No successful source reading is used.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import isqrt

from adding_a_local_correction_to_a_public_parity import Cut, parity
from choosing_the_parity_after_shuffling_every_address import separate
from one_corrected_parity_on_all_active_dummy_pairs import (
    Observations, degree_cap, low_weights,
)
from reading_a_parity_without_an_anchored_public_word import chart
from square_root_gain_from_the_dummy_public_differences import make, packed, square
from translations_of_a_sparse_public_difference import Field, solve, trim


def linearize(P):
    """Affine descriptions of all exterior positions on the relaxation.

    Work with bit zero as the constant, then one bit per free seed.
    The seed positions are the original zero-based bit indices plus one.
    """
    forms = {}
    for site in P.sites:
        if site-1 not in P.rows:
            forms[site] = 1 << site
            continue
        lhs,c = P.rows[site-1]
        assert lhs.bit_length() == site
        lhs ^= 1 << (site-1)
        while lhs:
            b = lhs & -lhs
            c ^= forms[b.bit_length()]
            lhs ^= b
        forms[site] = c
    return forms


def reduced(nbits, masks):
    """Restriction to pivot columns preserves the range of all these forms."""
    pivots = {}
    for z in masks:
        while z:
            j = z.bit_length()-1
            if j not in pivots:
                pivots[j] = z
                break
            z ^= pivots[j]
    assert len(pivots) <= nbits
    return tuple(sorted(pivots))


def definitions(P,forms,boundary):
    """Read any two-input quadratic truth tables up to an affine alias."""
    triples = defaultdict(set)
    binary = defaultdict(set)
    for clause in P.payload:
        row = tuple(sorted(clause,key=abs))
        triples[tuple(map(abs,row))].add(sum(int(x<0)<<i for i,x in enumerate(row)))
    for scope,invalid in triples.items():
        for i,j in combinations(range(3),2):
            other = 1 << (3-i-j)
            for x in invalid:
                if x^other in invalid:
                    binary[scope[i],scope[j]].add(((x>>i)&1) + 2*((x>>j)&1))
    wanted = {forms[u]>>1 for u in boundary}
    options = {}
    for scope,invalid in sorted(triples.items()):
        if all(forms[v]>>1 not in wanted for v in scope):
            continue
        for k,w in enumerate(scope):
            i,j = [v for v in range(3) if v!=k]
            # Use only binary implications that contain the output.
            # An extra condition on the two inputs can remove rows of
            # a genuine truth table without invalidating the gate.
            valid = [x for x in range(8) if x not in invalid and all(
                ((x>>u)&1)+2*((x>>v)&1) not in binary[scope[u],scope[v]]
                for u,v in combinations(range(3),2) if k in (u,v))]
            if len(valid)!=4:
                continue
            table = {((x>>i)&1)+2*((x>>j)&1):(x>>k)&1 for x in valid}
            if len(table)!=4 or sum(table.values())%2!=1:
                continue
            a,b = forms[scope[i]],forms[scope[j]]
            image = sum((y^(forms[w]&1))<<x for x,y in table.items())
            options.setdefault(forms[w]>>1,(a,b,image))
    out = []
    for v in boundary:
        z = forms[v]
        if z>>1 in options:
            a,b,e = options[z>>1]
            out.append((a,b,e^(15*(z&1))))
        else:
            out.append((z,))
    return out


def boundary_closure(P,active,use):
    forms = linearize(P)
    out = definitions(P,forms,active) if use else [(forms[v],) for v in active]
    pivot = reduced(2*len(active),(u>>1 for row in out for u in row[:2]))
    def evaluate(z):
        seed = 1 | sum(((z>>j)&1) << (b+1) for j,b in enumerate(pivot))
        answer = 0
        for i,row in enumerate(out):
            y = parity(row[0]&seed)
            if len(row)==3:
                y = row[2]>>(y+2*parity(row[1]&seed)) & 1
            answer |= y<<i
        return answer
    return len(pivot),evaluate,sum(len(t)==3 for t in out)


def expansion(r,cap,f):
    """Integer keys and values pack multilinear monomials and outputs."""
    result = {u:f(u) for u in low_weights([1<<i for i in range(r)],cap)}
    for j in range(r):
        for u in result:
            if u>>j&1:
                result[u] ^= result[u^(1<<j)]
    return {u:c for u,c in result.items() if c}


def generic_periods(r,poly):
    """Use the explicit sparse shift test, one component per varying bit."""
    pairs = []
    for j in range(max(poly.values(),default=0).bit_length()):
        f = {tuple((u>>i)&1 for i in range(r)):1 for u,c in poly.items() if c>>j&1}
        if f:
            pairs.append((f,f))
    anchor,U = solve(Field(2),r,pairs)
    assert not any(anchor)
    piv = reduced(r,[sum(x<<i for i,x in enumerate(v)) for v in U])
    return tuple(i for i in range(r) if i not in piv)


def periods(r,poly):
    """Specialize the same descent to a low-degree binary multilinear map.

    Subsets of a monomial's positions have at most 2^degree elements.
    That step has polynomial cost under the degree bound of the walk.
    """
    def lead(a):
        shift = sum(x<<i for i,x in enumerate(a))
        coeff = defaultdict(int)
        for u,c in poly.items():
            h = shift&u
            x = h
            while x:
                coeff[u^x] ^= c
                x = (x-1)&h
        best = max((i for i,c in coeff.items() if c),default=None)
        if best is not None:
            return (best,coeff[best].bit_length()-1),1
    dirs = [tuple(int(i==j) for j in range(r)) for i in range(r)]
    anchor,U = trim(Field(2),(0,)*r,dirs,lead)
    assert not any(anchor)
    piv = reduced(r,[sum(x<<i for i,x in enumerate(v)) for v in U])
    return tuple(i for i in range(r) if i not in piv)


def weighted(events):
    """All live events, including triangles. Keys need not be chords."""
    s = len(events)
    if not s:
        return {0:1}
    defects = Counter(x^y for x in events for y in events)
    loss = max(defects[z] for z in events)
    q = isqrt(s-1)+1+loss
    return square({0:q}|{z:-1 for z in events})


@dataclass
class Reading:
    loops: tuple
    gates: int
    r: int
    b: int
    calls: int
    all_changes: frozenset | None
    terms: dict | None


def read(n,H,use=True,power=2):
    """List every admitted diagonal change if the quotient is small."""
    info = separate(n,H)
    if not info:
        return
    d,sites,active = info
    if d<4 or d>2*n.bit_length()**2 or d&(d-1):
        return
    _,index = chart(n,H)
    loops = tuple(index[j,j] for j in range(d))
    try:
        obs = Observations(n,H,sites)
    except ValueError:
        return
    active = sorted(active)
    r,point,count = boundary_closure(obs.test,active,use)
    slots = [obs.test.sites.index(t) for t in active]
    # No clause entirely in the exterior is needed from here on.
    # Only address inputs matter to the late graph. Filler bits are free.
    obs.test.rows = {}
    calls = 0
    def difference(z):
        nonlocal calls
        calls += 1
        y = point(z)
        pos = sum(((y>>i)&1)<<j for i,j in enumerate(slots))
        p = obs.pair(pos)
        if not p:
            raise ValueError("no formal propagation")
        return packed(p[0]^p[1],loops)
    try:
        poly = expansion(r,(1+int(count>0))*degree_cap(d,2*d**3),difference)
    except ValueError:
        return
    cols = periods(r,poly)
    b = len(cols)
    if 2**b>n**power:
        return Reading(loops,count,r,b,calls,None,None)
    Z = frozenset(_evaluate(poly,t) for t in low_weights([1<<i for i in cols],b))
    return Reading(loops,count,r,b,calls,Z,weighted(Z-{0}))


def _evaluate(poly,t):
    value = 0
    for u,v in poly.items():
        if u&t==u:
            value ^= v
    return value


def choose(n,H,bits,power=2):
    answer = read(n,H,power=power)
    if not answer or not answer.terms:
        return Cut(bits(n),(),0)
    return make(n,answer.loops,answer.terms,bits)
