"""Independent formal expansions, Boolean controls and large exponent limits."""

from itertools import product
from math import comb
from random import Random
from translations_of_a_sparse_public_difference import Field, lead, solve, digit_rows


def add(F, terms, idx, value):
    a = F.add(terms.get(idx,0), value)
    if a:
        terms[idx] = a
    else:
        terms.pop(idx,None)


def reference(F, f, a):
    g = {}
    for u,c in f.items():
        for v in product(*(range(i+1) for i in u)):
            t = c
            for x,i,j in zip(a,u,v,strict=True):
                t = F.mul(t,comb(i,j)%F.p)
                for _ in range(i-j):
                    t = F.mul(t,x)
            if t:
                add(F,g,v,t)
    return g


def direct(F,f,g,a):
    out = reference(F,f,a)
    for u,c in g.items():
        add(F,out,u,F.mul(c,F.p-1))
    return (max(out),out[max(out)]) if out else None


def all_points(F, result):
    if result is None:
        return set()
    x, directions = result
    seen = {x}
    for v in directions:
        old = len(seen)
        seen = {F.scaled_add(w,j,v) for w in seen for j in range(F.p)}
        assert len(seen)==F.p*old
    return seen


def exact(F, n, checks, bound, seed):
    rng = Random(seed)
    A = list(product(range(F.q), repeat=n))
    def poly():
        return {tuple(rng.randrange(bound) for i in range(n)):rng.randrange(1,F.q)
                for _ in range(1+rng.randrange(4))}
    count = good = dots = 0
    for t in range(checks):
        b = rng.choice(A)
        pairs = []
        possible = set(A)
        for i in range(1+int(t%5==0)):
            f = poly()
            g = f.copy() if t%3==0 else reference(F,f,b) if t%3==1 else poly()
            if t%7==6:
                add(F,g,(0,)*n,rng.randrange(1,F.q))
            pairs.append((f,g))
            for a in A:
                d = direct(F,f,g,a)
                assert lead(F,f,g,a)==d
                count += 1
                if d:
                    possible.discard(a)
        ans = solve(F,n,pairs)
        assert all_points(F,ans)==possible
        good += bool(possible)
        dots += len(possible)
    print('direct', F.q,n,checks,'leaders',count,'nonempty',good,'shifts',dots,flush=True)
    return count


def all_binary():
    # Every Boolean two-input map, including our first unaligned diagonal.
    one = tuple(product(range(2),repeat=2))
    bank = [{a:1 for i,a in enumerate(one) if k>>i&1} for k in range(16)]
    F = Field(2)
    for f,g in product(bank,repeat=2):
        assert all_points(F,solve(F,2,[(f,g)]))=={a for a in one if reference(F,f,a)==g}
    # Formal equivalence differs from testing all field values, even at an
    # abstract unary address. The stabilizer does not admit scaling by 3.
    F = Field(2,(1,1))
    f = {(2,):1,(1,):1}
    assert all_points(F,solve(F,1,[(f,f)]))=={(0,),(1,)}
    assert all_points(F,solve(F,1,[(f,dict(f)|{(0,):1})]))=={(2,),(3,)}
    bad = {(F.q,):1,(1,):1}
    assert all(F.power(x,F.q)==x for x in range(F.q))
    assert solve(F,1,[(bad,{})]) is None
    assert solve(F,0,[({():1},{})]) is None
    assert solve(F,0,[({}, {})])==((),())
    print('binary 256', 'prime-only cosets and finite-function collision')


def large():
    # Four large binary exponents. (X+1)^(2^i+2^j) has four terms.
    F = Field(2,(1,1,0))
    u = (1<<153)+(1<<65)
    h = (1<<105)+(1<<46)
    f = {(u,h):7,(0,0):3}
    g = {(i,j):7 for i in (0,1<<153,1<<65,u) for j in (0,1<<105,1<<46,h)}
    g[(0,0)] ^= 3
    assert solve(F,2,[(f,g)])==((1,1),())
    # 2^61-1 is prime. An upper cluster that cancels must leave
    # zero trace on coefficients in a much lower block.
    p = (1<<61)-1
    F = Field(p)
    U = p-2
    rows = digit_rows(F,[U,U,U-4,7,7],[2,2,13,4,3])
    hits = [(j,F.dot(row,(1,p-1,0,1,p-1))) for j,row in rows]
    assert max(z for z in hits if z[1])==(6,7)
    assert len(rows)<30
    # Two identical top terms can only cancel without a shift. Look
    # past the cluster on a lower variable held at an unknown shift.
    e = p**5
    f = {(U,0):1,(7,0):1,(0,e):1}
    g = f|{(0,0):12121}
    assert solve(F,2,[(f,g)])==((0,12121),())
    # Top cancellation between f and g at a monomial can also be
    # followed by detection at a small drop within that same block.
    assert lead(F,f,g,(1,12121))==((U-1,0),U)
    print('large',p,'kept',len(rows),'at nominal',U,'largest bits',e.bit_length())


if __name__=='__main__':
    all_binary()
    large()
    total=0
    for i,(F,n,B,T) in enumerate(((Field(2),3,4,32),(Field(3),2,6,36),
                                    (Field(2,(1,1)),2,4,24),
                                    (Field(3,(1,0)),1,14,36),
                                    (Field(5,(2,0)),1,11,18),
                                    (Field(19),1,20,24))):
        total += exact(F,n,T,B,903+i)
    print('checked',total,'leading entries')
