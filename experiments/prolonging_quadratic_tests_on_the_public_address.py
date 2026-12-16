"""Build the next homogeneous relation space from just the preceding maps.

Letter zero denotes the homogenising variable, not a pinned zero.
Other letters are numbered from one. A relation is a list of ordered
pairs of letters with implicit coefficient one over F_2.
"""


def ones(x):
    while x:
        bit = x & -x
        yield bit.bit_length()-1
        x ^= bit


def insert(rows,x):
    while x:
        j = x.bit_length()-1
        if j not in rows:
            rows[j] = x
            return
        x ^= rows[j]


def apply(table,x):
    y = 0
    for i in ones(x):
        y ^= table[i]
    return y


def quotient(n,rows):
    forms = []
    free = []
    for i in range(n):
        if i in rows:
            forms.append(apply(forms,rows[i]^(1<<i)))
        else:
            forms.append(1<<len(free))
            free.append(i)
    return forms,free


def base(n):
    for j in range(1,n+1):
        yield ((j,j),(j,0))
        for i in range(j):
            yield ((i,j),(j,i))


def eigen(maps):
    """Return candidate row eigenvalue strings. Every solution occurs."""
    r = len(maps[0])
    rows = {0: [1<<i for i in range(r)]} if r else {}
    for j,M in enumerate(maps):
        nxt = {}
        for y,V in rows.items():
            incoming = [sum((((M[i]&v).bit_count()&1)<<i) for i in range(r))
                        for v in V]
            for val in (0,1):
                pivots = {}
                keep = []
                for v,w in zip(V,incoming,strict=True):
                    if val:
                        w ^= v
                    while w:
                        key = w.bit_length()-1
                        if key not in pivots:
                            pivots[key] = (v,w)
                            break
                        t,u = pivots[key]
                        w ^= u
                        v ^= t
                    if w==0:
                        keep.append(v)
                if keep:
                    nxt[y | (val<<j)] = keep
        assert sum(map(len,nxt.values()))<=r
        rows = nxt
    return sorted(rows)


def prolong(n,relations,cap):
    """Return dimensions inspected, then all verified points or None."""
    rels = list(base(n))+[tuple(row) for row in relations]
    assert n>0 and all(0<=i<=n and 0<=j<=n for R in rels for i,j in R)
    a,b = 1,n+1
    prev = [[1<<i] for i in range(n+1)]
    sizes = [a,b]
    for t in range(2,n+2):
        if b>cap:
            return sizes,None
        rows = {}
        for u in range(a):
            for R in rels:
                z = 0
                for i,j in R:
                    z ^= prev[i][u]<<(j*b)
                insert(rows,z)
        F,free = quotient((n+1)*b,rows)
        c = len(free)
        sizes.append(c)
        if c>cap:
            return sizes,None
        if all(v<b for v in free):
            # Multiplication by letter zero is onto. Choose one lift
            # of each basis vector from the first b columns.
            maps = [[F[j*b+v] for v in free] for j in range(1,n+1)]
            def ok(y):
                v = (y<<1)|1
                return all(not sum((v>>i)&(v>>j)&1 for i,j in R)%2 for R in rels)
            return sizes,[x for x in eigen(maps) if ok(x)]
        a,b = b,c
        prev = [F[j*a:(j+1)*a] for j in range(n+1)]
    raise AssertionError("the Boolean relations must span by degree n+1")


def minors(k):
    def p(i,j):
        return 1+k*i+j
    for i in range(k):
        for j in range(k):
            for u in range(i):
                for v in range(j):
                    yield ((p(i,j),p(u,v)),(p(i,v),p(u,j)))


def matrix(k,x,y):
    return sum(y<<(k*i) for i in ones(x))


def rank_one_size(k,t):
    from math import comb
    if t==0:
        return 1
    short = sum(comb(k,j) for j in range(1,t))
    return 1+short**2+2*comb(k,t)*comb(k+t-1,t)-comb(k,t)**2


def pilot(k):
    if k>=4:
        sizes,small = prolong(k*k,minors(k),4**k)
        assert small is None
        print('decline',k,sizes,flush=True)
    sizes,Y = prolong(k*k,minors(k),8**k)
    assert sizes==[rank_one_size(k,t) for t in range(k+2)]
    direct = sorted({matrix(k,x,y) for x in range(1<<k) for y in range(1<<k)})
    assert Y==direct
    print(k,sizes,len(direct),flush=True)


if __name__=='__main__':
    for k in range(1,6):
        pilot(k)
