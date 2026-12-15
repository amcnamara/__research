"""A publicly recognizable mixing of the activated triple print.

Rows list the monomials of one Boolean quadratic. 0 is constant, 1..N are
the variables and (N+1)*i+j with 0<i<j represents a product. Neither
the input permutation nor an activation list is supplied to observe().
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from random import Random

from check_dependent_parity_squares_on_mixed_quadratic_rows import size, monomial, value
import affine_projections_before_selecting_hidden_parity_defaults as raw


def product_row(N,i,j,t,p):
    result = set()
    for u in ([i] if i==p else (i,t)):
        for v in ([j] if j==p else (j,t)):
            result ^= {monomial(N,u,v)}
    return result


def linear_row(linear,a,p,t):
    return set(linear) ^ ({t} if len(set(linear)-{a,p})%2 else set())


def emit(n,H,position,seed):
    N = size(n)
    rng = Random(seed)
    perm = list(range(1,N+1))
    rng.shuffle(perm)
    it = iter(perm)
    a,b,r = next(it),next(it),next(it)
    old = [next(it) for j in range(n)]
    p = old[position]
    # The first slack is inactive because the first two old sites are idle.
    t = perm[-8*(n*(n-1)*(n-2)//6)]
    star = monomial(N,r,t)
    def edge(j):
        m = monomial(N,r,j)
        return {m} if j in (a,p,t) else {m,star}

    rows = [(0,monomial(N,a,b)), (monomial(N,r,a),)]
    symbols = {():a,**{(j,):v for j,v in enumerate(old)}}
    for length in (2,3):
        for J in combinations(range(n),length):
            g = next(it)
            symbols[J] = g
            rhs = product_row(N,symbols[J[:-1]],symbols[J[-1:]],t,p)
            rows.append(tuple(sorted(rhs ^ {g,t})))
    for J,z in symbols.items():
        if J:
            rows.append(tuple(sorted(edge(z))))
    active = set(H)
    for J in combinations(range(n),3):
        m = sum(1<<i for i in J)
        for v in range(8):
            g = next(it)
            row = edge(g)
            name = (m,sum(1<<i for k,i in enumerate(J) if (v>>k)&1))
            if name in active:
                assert g != t
                active.remove(name)
                delta = {symbols[tuple(i for k,i in enumerate(J) if (e>>k)&1)]
                         for e in range(8) if e&v==v}
                row ^= linear_row(delta,a,p,t)
            rows.append(tuple(sorted(row)))
    assert not active and next(it,None) is None
    rng.shuffle(rows)
    return N,rows,old,p


@dataclass
class Observed:
    N: int
    a: int
    b: int
    variables: list
    masks: dict
    H: list
    marker: int

    def lift(self,w):
        out = bytearray(self.N+1)
        out[0]=out[self.a]=out[self.b]=1
        for j,m in self.masks.items():
            out[j] = int(w&m==m)
        return bytes(out)

    def pin(self,b):
        # Refute only from actual triggers on an exhausted set.
        n = len(self.variables)
        G = raw.links(n,self.H)
        edges = {p >> 1 for ab in G.values() for arm in ab for p in arm}
        centers,paths = [],0
        for c in raw.parts(G):
            internal = [e for e in edges if e&c]
            if c.bit_count()==3 and len(internal)==2:
                centers.append(internal[0]&internal[1])
                paths |= c
        mark = self.masks[self.marker]
        assert mark in centers
        centers.remove(mark)
        ties = [p for ab in G.values() for arm in ab for p in arm if (p>>1)&paths]
        missed = tested = 0
        for settings in product((0,1),repeat=len(centers)):
            tested += 1
            E = [2*mark+b]+G[mark][b]
            for c,v in zip(centers,settings):
                E += [2*c+v]+G[c][v]
            if raw.solve(n,E) is None:
                continue
            w = raw.solve(n,E+ties)
            if w is not None and all(w&m!=z for m,z in self.H):
                word = self.lift(w)
                assert word[self.marker]==b
                return "YES",word,tested
            missed += 1
        return ("OPEN" if missed else "NO"),None,tested


def observe(N,rows):
    """Read anchors, monomial wires and the actual marker from the file."""
    n = 3
    while size(n)<N:
        n += 1
    assert size(n)==N
    def decode(f):
        i,j = divmod(f,N+1)
        assert 0 < i < j <= N
        return i,j
    ((_,anchor),) = (row for row in rows if 0 in row)
    ends = set(decode(anchor))
    ((a,r),) = ((i,j) if i in ends else (j,i) for row in rows
                if len(row)==1 and row[0]>N for i,j in [decode(row[0])]
                if i in ends or j in ends)
    b, = ends-{a}
    # Only the masked center edges carry r. Their repeating endpoint is t.
    counts = Counter(f for row in rows for f in row if f>N and r in decode(f))
    star,_ = counts.most_common(1)[0]
    t, = set(decode(star))-{r}
    assert t not in (a,b)
    (p,) = (next(iter(set(decode(row[0]))-{r})) for row in rows
             if len(row)==1 and row[0] in counts
             and row[0] not in (star,monomial(N,r,a)))
    assert len({a,b,p,t,r})==5
    masks,links = {},[]
    active = []
    for encoded in rows:
        assert encoded and all(x<y for x,y in zip(encoded,encoded[1:]))
        if encoded == (0,anchor):
            continue
        polar = {f for f in encoded if f>N}
        if polar & counts.keys():
            # Since r vanishes, only the exact affine tail contributes.
            assert polar <= counts.keys()
            tail = {j for j in encoded if j<=N}
            if tail:
                assert tail==linear_row(tail-{t},a,p,t)
                active.append(tail-{t})
            continue
        (main,) = (f for f in polar if t not in decode(f))
        i,j = decode(main)
        g, = set(encoded) ^ product_row(N,i,j,t,p) ^ {t}
        assert 1<=g<=N and not {i,j,g} & {t,r,a,b} and g!=p
        links.append((i,j,g))
    outputs = {g for i,j,g in links}
    assert len(outputs)==len(links)
    old = sorted({x for i,j,g in links for x in (i,j)}-outputs)
    assert len(old)==n and p in old
    masks.update((v,1<<k) for k,v in enumerate(old))
    for _ in range(2):
        for i,j,g in links:
            if i in masks and j in masks:
                assert not masks[i] & masks[j]
                masks[g] = masks[i] | masks[j]
    assert len(masks)==len(links)+n
    assert len(set(masks.values()))==len(masks)
    assert all(m.bit_count()<=3 for m in masks.values())
    H = []
    for clause in active:
        rows_of_monomials = {masks[j] if j!=a else 0 for j in clause}
        scope, = (m for m in rows_of_monomials if m.bit_count()==3)
        v = scope
        for m in rows_of_monomials:
            v &= m
        check = {v}
        for i in raw.bits(scope^v):
            check |= {s|(1<<i) for s in check}
        assert check==rows_of_monomials
        H.append((scope,v))
    return Observed(N,a,b,old,masks,H,p)


def requested(N,rows,j,b):
    obs = observe(N,rows)
    assert j==obs.marker
    ans,x,count = obs.pin(b)
    if x is not None:
        assert not any(value(N,x,row) for row in rows)
    return ans,x,count
