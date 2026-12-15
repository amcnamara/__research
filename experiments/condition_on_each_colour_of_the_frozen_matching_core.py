"""Alternative covers indexed by the omitted D set and chosen special labels."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, perm, prod


def expected(d, a, k, j):
    if k<2*j:
        return F(0)
    ways = comb(d,k)*comb(a,j)**3*comb(2*d-2*a,k-2*j)
    return ways*F(2**k, comb(2*d,k))**3


def small():
    d, a = 2,1
    labels = range(5)
    ways,by_type = Counter(),Counter()
    for slots in product(*(list(permutations(set(labels)-{i})) for i in range(3))):
        score = 0
        for bits in product((0,1), repeat=d+len(labels)):
            D, C = bits[:d], bits[d:]
            if not all(D[h]+C[row[2*h]]+C[row[2*h+1]]==1
                       for row in slots for h in range(d)):
                continue
            k = d-sum(D)
            j = C[0]
            assert C[:3] == (j,j,j) and sum(C[3:])==k-2*j
            by_type[k,j] += 1
            score += 1
        ways[score] += 1
    N = factorial(2*d)**3
    assert sum(ways.values())==N and not ways[0]
    for k in range(d+1):
        for j in range(2):
            assert expected(d,a,k,j)==F(by_type[k,j],N)
    print('all small wirings',N,'covers',dict(ways),'types',dict(by_type))


def formula_cuts(d,a):
    # Classify the selected side by its D,C sets. For one colour count the
    # unmixed and split rows from the number of occupied sockets.
    def image(k, b):
        h = Counter()
        # Ordered pairs of C bits. A mixed row can have one or two errors.
        for u in product((0,1), repeat=2*d):
            if sum(u)!=b:
                continue
            cost = sum(0<((i<k)+u[2*i]+u[2*i+1])<3 for i in range(d))
            h[cost]+=1
        return h

    tally = Counter()
    for k in range(d//2+1):
        for x in product(range(a+1),repeat=3):
            for w in range(2*d-2*a+1):
                if k==w==sum(x)==0:
                    continue
                count = comb(d,k)*comb(2*d-2*a,w)*prod(comb(a,t) for t in x)
                b = [w+sum(x)-t for t in x]
                denom = prod(comb(2*d,n) for n in b)
                dist = [image(k,n) for n in b]
                for costs in product(*dist):
                    z = sum(costs)
                    for raised in range(3-z):
                        # Exactly these 'raised' split rows join their minority.
                        if raised<=z:
                            ways = prod(p[c] for p,c in zip(dist,costs))
                            tally[k,z+raised] += F(count*ways*comb(z,raised),denom)
    return tally


def bit_cuts(slots):
    # Each bit position fixes a side for the seven variable vertices. Count
    # the number of rows meeting both sides. One split has two choices.
    columns = [sum(1<<i for i in range(128) if (i>>j)&1) for j in range(7)]
    masks = [sum(1<<i for i in range(1,128) if (i&3).bit_count()==h) for h in (0,1)]
    out = Counter()
    for p in slots:
        for h in (0,1):
            z,o,t = masks[h],0,0
            for row in p:
                for v in range(2):
                    x,y = [columns[k+2] for k in row[2*v:2*v+2]]
                    split = (x^y)|(x^columns[v])
                    t,o,z = (t&~split)|(o&split),(o&~split)|(z&split),z&~split
            for i,value in enumerate((z,o,t)):
                out[h,i]+=value.bit_count()
            out[h,2]+=o.bit_count()
    return out


def count_cycles(orders):
    # Ordinary vertices 3,4 and no repeated star. Enumerate both types of
    # simple contracted cycles at d=2, including two parallel edges.
    total = Counter()
    for p in orders:
        inc = {(v,c):[] for v in range(2) for c in (3,4)}
        for i,row in enumerate(p):
            for c in (3,4):
                inc[row.index(c)//2,c].append(i)
        total[2]+=sum(comb(len(t),2) for t in inc.values())
        for u,v,x,y in product(*inc.values()):
            total[2+(u!=v)+(x!=y)]+=1
    return total


def oriented_types(t):
    # Alternating C labels and stars, starting at a C vertex. The socket
    # pair on a star can use one row in two ways, or two rows in four ways.
    out = Counter()
    for labels in product(range(3),repeat=2*t):
        if any(labels[2*i-1]==labels[2*i] for i in range(t)):
            continue
        h = sum(labels[2*i]!=labels[2*i+1] for i in range(t))
        out[t+h,tuple(labels.count(i) for i in range(3))]+=2**(t+h)
    return out


def formula_cycles(d=None, a=1):
    tally = Counter()
    for t in range(1,7 if d is None else d+1):
        for (r,occ),n in oriented_types(t).items():
            if d is None:
                tally[r] += F(n,2*t*2**t)
            else:
                tally[r] += F(n*perm(d,t)*perm(2*d-2*a,t),
                              2*t*prod(perm(2*d,e) for e in occ))
    return tally


def incidence():
    P = list(product(*(list(permutations(set(range(5))-{i})) for i in range(3))))
    for actual, want in ((bit_cuts(P),formula_cuts(2,1)),
                         (count_cycles(P),formula_cycles(2,1))):
        assert all(actual[k]==want[k]*len(P) for k in set(actual)|set(want))
        print('total',sorted(actual.items()))
    via_paths = formula_cycles()
    for r in range(2,7):
        assert via_paths[r]==F(4**r+3*(-2)**r+2,2*r)
        print('length',2*r,'limiting mean',via_paths[r])


if __name__=='__main__':
    small()
    incidence()
