"""Check the loss under degree-compatible affine changes on a small false system.

Degree two gives a fully enumerable switch. For the genuine order-twenty
obstruction the local nonrefutation uses boundary expansion instead.
"""

from functools import cache
from itertools import combinations
from random import Random

from surviving_public_selector_monomials import add, bits, order, product_term


def degree_two_closure(n,eqs):
    """Allow multiplication whenever the *result* stays multilinear of degree two."""
    basis = {}
    for f in eqs:
        add(basis,f)
    while True:
        old = len(basis)
        for i in range(n):
            # Kernel of the outgoing degree-three component on the whole span.
            pivots = {}
            for f in list(basis.values()):
                y = product_term(f,1<<i)
                while y:
                    j = max(y,key=order)
                    if j.bit_count()<=2:
                        add(basis,y)
                        break
                    if j not in pivots:
                        pivots[j] = y
                        break
                    y ^= pivots[j]
        if len(basis)==old:
            return basis


def local():
    # s=0 has a unique zero solution, s=1 asks for four pigeons in three holes.
    s = 1
    rows = [[1<<(1+3*i+h) for h in range(3)] for i in range(4)]
    eqs = [{s,*row} for row in rows]
    for row in rows:
        eqs.extend([{x,x|s} for x in row])
    for group in rows+list(zip(*rows)):
        eqs.extend([{x|y} for x,y in combinations(group,2)])
    assert [a for a in range(8192)
            if all(sum(a&v==v for v in f)%2==0 for f in eqs)]==[0]
    fake = {0}
    for i in range(13):
        fake.add(1<<i)
        fake.add((1<<i)|s)
    for r,t in combinations(rows,2):
        for h in range(3):
            fake.add(r[h]|t[(h+1)%3])
    pc = degree_two_closure(13,eqs)
    assert all(len(fake&f)%2==0 for f in pc.values())
    assert s in fake and 0 in fake
    print("variables, generated relations, fake monomials",13,len(pc),len(fake))
    return fake


def fresh(columns,x):
    while x:
        p = x.bit_length()-1
        if p not in columns:
            columns[p] = x
            return True
        x ^= columns[p]
    return False


def mix(n,rng):
    # Extra bit zero records a translation. Every operation is invertible.
    columns = [(2<<i)|rng.randrange(2) for i in range(n)]
    for _ in range(5*n):
        a,b = rng.sample(range(n),2)
        columns[a] ^= columns[b]
    rng.shuffle(columns)
    return columns


def trial(fake,rng,r):
    # r free switches, two parity restrictions, one genuine pin.
    m = r+3
    forms = [1<<i for i in range(r)]+[(1<<r)-1,3,0]
    labels = [None]+[(i,j) for i in range(m) for j in range(13)]
    n = len(labels)-1
    columns = mix(n,rng)
    loc = {1<<i:1<<(1+i) for i in range(r)}
    for i,j in combinations(range(r),2):
        loc[(1<<i)+(1<<j)] = 1<<(len(loc)+1)

    def linear(mask):
        return sum(loc[x] for x in bits(mask))

    def image(a,b):
        if a is None and b is None:
            return 1
        if a is None:
            return linear(forms[b[0]])
        if b is None:
            return linear(forms[a[0]])
        i,k = a
        j,l = b
        if i==j:
            return linear(forms[i]) if ((1<<k)|(1<<l)) in fake else 0
        val = 0
        for x in bits(forms[i]):
            for y in bits(forms[j]):
                val ^= loc[x|y]
        return val

    table = [[image(i,j) for j in labels] for i in labels]

    @cache
    def partial(x,b):
        out = 0
        v = table[x.bit_length()-1]
        for y in bits(b):
            out ^= v[y.bit_length()-1]
        return out

    def evaluate(a,b):
        out = 0
        for x in bits(a):
            out ^= partial(x,b)
        return out

    seeds = [evaluate(1,c) for c in columns]
    # Diagonal evaluation in characteristic two is linear.
    assert seeds==[evaluate(c,c) for c in columns]
    pair = {(i,j):evaluate(columns[i],columns[j]) for i,j in combinations(range(n),2)}
    for index in (lambda i,j:(j,i),lambda i,j:(i,j)):
        span = {0:1}
        keep = [i for i,x in enumerate(seeds) if fresh(span,x)]
        assert len(keep)==r
        root = [(i,j) for i,j in sorted(pair,key=lambda ij:index(*ij))
                if fresh(span,pair[i,j])]
        # Every rejected column could be a leader of an equation invisible
        # to the responses. Even this enlarged test leaves a complete clique.
        assert set(root)==set(combinations(keep,2))
        assert len(span)==1+r+r*(r-1)//2
    return len(pair)


def incompatible(m):
    # A separate priority at degree two can put the rejected copies first.
    # The duplicate slots y_i equal x_i already at degree one.
    n = 2*m
    loc = {}
    def image(i,j):
        p = (1<<(i%m))|(1<<(j%m))
        return loc.setdefault(p,1<<len(loc))
    span = {}
    keep = [i for i in range(n) if fresh(span,image(i,i))]
    pairs = [p for p in reversed(list(combinations(range(n),2)))
             if fresh(span,image(*p))]
    assert keep==list(range(m)) and set(pairs)==set(combinations(range(m,n),2))
    print("incompatible order, true assignments, survivors",1<<m,1+m)


if __name__=="__main__":
    test = local()
    rng = Random(222)
    for size in (2,4,6,9,12):
        amount = sum(trial(test,rng,size) for _ in range(4))
        print("switches, free directions, columns, unavoidable",
              size+3,size,amount,1<<size)
    incompatible(12)
