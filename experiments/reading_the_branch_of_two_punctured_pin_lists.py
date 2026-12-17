"""Filtered rank on two punctured cubes, and a signed sparse-square law."""

from itertools import combinations,product


def rank(vectors):
    space = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i in space:
                v ^= space[i]
            else:
                space[i] = v
                break
    return len(space)


def test_degree(w,n):
    # Each symbol is one of two disjoint nonzero w-bit lists.
    d = (1<<w)-1
    points = list(product(range(2*d),repeat=n))
    full = (1<<len(points))-1
    rows = []
    low = [full]
    side = 0
    for slot in range(n):
        h = sum((p[slot]//d)<<i for i,p in enumerate(points))
        side ^= h
        symbol = [full,h]
        for sign in range(2):
            for m in range(1,d):
                v = sum(1<<i for i,p in enumerate(points) if
                        p[slot]//d==sign and ((1+p[slot]%d)&m)==m)
                symbol.append(v)
                if m.bit_count()==1:
                    low.append(v)
        rows.append(symbol)
    assert len(low)==1+2*w*n
    basis = []
    test = []
    for s in product(range(2*d),repeat=n):
        p = full
        for a,b in zip(s,rows):
            p &= b[a]
        basis.append(p)
        if next((j for j in s if j<2),None)==0:
            test.append(p)
    assert rank(basis)==len(basis)
    assert 2*len(test)==len(points)-(2*d-2)**n
    terms = [full]
    for r in range(1,w):
        for J in combinations(low[1:],r):
            z = full
            for t in J:
                z &= t
            terms.append(z)
    if w==2:
        polynomials = [0]
        for z in terms:
            polynomials.extend([z^x for x in polynomials])
    else:
        from random import Random
        rng = Random(988)
        polynomials = [0,full]
        for _ in range(24):
            value = 0
            for t in terms:
                if rng.getrandbits(1):
                    value ^= t
            polynomials.append(value)
    best = 0
    for p in polynomials:
        for delta in (side^p, full^side^p):
            assert rank(v&delta for v in test)==len(test)
            best = max(best,2*delta.bit_count()-len(points))
    print("punctured",w,n,len(points),len(test),len(polynomials),
          best,"<=",(2*d-2)**n,flush=True)


def parity(x):
    return x.bit_count()&1


def weight(u,block):
    return (2-sum(1-2*parity(u&v) for v in block))**2


def term_list(block):
    c = {0:2}
    for v in block:
        c[v] = -1
    parts = {}
    for u,t in c.items():
        for v,r in c.items():
            parts[u^v] = parts.get(u^v,0)+t*r
    return parts


def mass(terms,d,prefix,j):
    """Sum of all raw weights with the first j given bits."""
    return sum((1-2*parity(v&prefix))*c for v,c in terms.items()
               if v < 1<<j) << (d-j)


def interval(terms,d,coin):
    w = 0
    for j in range(d):
        left = mass(terms,d,w,j+1)
        if coin>=left:
            w |= 1<<j
            coin -= left
    assert 0<=coin<mass(terms,d,w,d)
    return w


def short_answer(n,clauses,table,z,t):
    # The reduced example has one diagonal site per high cell.
    from short_changes_on_all_signed_rows_of_the_public_walk import incidence
    sites = incidence(n,clauses)
    V = [sum((table.get(a,0)>>i&1)<<j for j,a in enumerate(sites))
         for i in range(1<<t)]
    vertices = set(V)
    assert len(sites)==8 and len(vertices)==8 and 0 not in vertices
    assert all((x^y) not in vertices for x in vertices for y in vertices)
    periods = [a for a in range(1<<t)
               if all(V[i]==V[i^a] for i in range(1<<t))]
    assert len(periods)==4
    mask = next(b for b in range(1,1<<t)
                if not any(parity(b&a) for a in periods))
    for branch in (0,1):
        block = {v for i,v in enumerate(V) if parity(mask&i)==branch}
        assert len(block)==4
        terms = term_list(block)
        size = mass(terms,8,0,0)
        assert size==2048
        bins = [0]*256
        for coin in range(size):
            bins[interval(terms,8,coin)] += 1
        assert bins==[weight(u,block) for u in range(256)]
        hits = [sum(c*parity(u&v) for u,c in enumerate(bins)) for v in V]
        assert hits==[1536 if parity(mask&i)==branch else 1024
                      for i in range(32)]
        if parity(mask&z)==branch:
            print("measured",mask,"returns",branch,"hits",hits[z],
                  "substitute",sum(hits)//32,"of",size,flush=True)


if __name__=="__main__":
    test_degree(2,2)
    test_degree(3,2)
