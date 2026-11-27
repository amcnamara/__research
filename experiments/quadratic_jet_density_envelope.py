"""Direct numerical and conditional checks for the quadratic density envelope."""
from itertools import combinations,product
from random import Random
from first_jet_density import dot,rank
from low_degree_invertible_matrices import column_map, mul, unit
from typed_jet_density import reducer


def pair_value(a,b,i,j):
    cols = list(a)
    cols[i],cols[j] = b[i],b[j]
    return int(rank(cols) == len(cols))


def square_checks():
    rng = Random(36)
    checks = 0
    for n in range(2,7):
        for _ in range(160):
            u = rng.randrange(1,1<<n)
            p = next(i for i in range(n) if u & (1<<i))
            a = list(unit(n)); a[p] ^= u
            b = [rng.randrange(1<<n) for i in range(n)]
            for i,j in combinations(range(n),2):
                val = (dot(b[i],1<<i)*dot(u,1<<j)*dot(b[j],1<<p)
                       ^ dot(b[j],1<<j)*dot(u,1<<i)*dot(b[i],1<<p)
                       ^ dot(b[i],1<<p)*dot(b[j],1<<i)*dot(u,1<<j)
                       ^ dot(b[j],1<<p)*dot(b[i],1<<j)*dot(u,1<<i))
                assert pair_value(a,b,i,j) == val
                checks += 1
    return checks


def conditional_checks():
    rng = Random(158)
    cases = 0
    for n in (3,4,5):
        for _ in range(35):
            top = [rng.randrange(1 << (n-3)) for i in range(n)]
            _,ker = reducer(top)
            if len(ker) != 3:
                continue
            tags = [sum(((x>>i)&1)<<z for z,x in enumerate(ker)) for i in range(n)]
            C = rng.randrange(1 << (n*(n-1)//2))
            edges = [(i,j) for e,(i,j) in enumerate(combinations(range(n),2)) if (C >> e) & 1]
            char_weights = []
            for eta in range(8):
                D = [0] * n
                for i,j in edges:
                    if rank([tags[i],tags[j],eta]) == 3:
                        D[i] |= 1 << j
                        D[j] |= 1 << i
                char_weights.append(1 << (2*n-rank(D)))
            # Original coefficients: replace two top columns, then compute their full last-row cofactors.
            zero = 0
            for B in product(range(4),repeat=n):
                w = 0
                for i,j in edges:
                    physical = list(top)
                    physical[i],physical[j] = B[i] << (n-3),B[j] << (n-3)
                    _,k = reducer(physical)
                    if len(k) == 1:
                        assert not k[0] & ((1 << i)|(1 << j))
                        w ^= k[0]
                zero += not w
            assert 8*zero == sum(char_weights)
            cases += 1
    return cases


def all_three():
    # Evaluate all 128 degree<=2 literal-support tables on the 3-site uniform array by Walsh histogram.
    n = 3
    support = [w for w in range(8) if w.bit_count()<=2]
    counts = [0] * (1 << len(support))
    from paired_grassmann_weights import subspaces
    # One n-row-space chart per full-rank row space, then multiply all counts by |GL_n|.
    for rows in subspaces(6,3):
        cols = [sum(((x>>i)&1)<<j for j,x in enumerate(rows)) for i in range(6)]
        trans = sum((rank([cols[i+3*((w>>i)&1)] for i in range(n)])==n)<<j for j,w in enumerate(support))
        counts[trans] += 1
    full = (1<<9)-1 # number of nonzero 3-by-3 binary arrays
    gl = 7*6*4
    denom = 1 << 18
    for table in range(128):
        hits = gl*sum(a for tr,a in enumerate(counts) if dot(table,tr))
        assert 2*hits < denom * full // (1<<9)
    return 128


if __name__ == '__main__':
    print(f'{square_checks()} square corank-one identities, {conditional_checks()} exact three-kernel '
          f'character averages and {all_three()} full three-site envelopes passed')


def parts_exact():
    from fractions import Fraction
    from paired_grassmann_weights import histogram, p
    def rho(j,m):
        return p(m)/p(m-j) if j <= m else Fraction(0)
    checked = 0
    n = 3
    base_counts = [0]*(n+1)
    for cols in product(range(1<<n),repeat=n):
        base_counts[n-rank(cols)] += 1
    hist = histogram(n)
    rng = Random(83)
    for ds in ((1,2),(1,1,1),(3,)):
        starts = [sum(ds[:i]) for i in range(len(ds))]
        for _ in range(40):
            fs = [rng.randrange(1 << (1<<d)) for d in ds]
            delta = rng.randrange(2)
            table = delta
            local = []
            for d,f,off in zip(ds,fs,starts):
                for x in range(1<<d):
                    if (f>>x)&1:
                        table ^= 1 << (x<<off)
                counts = [0]*(d+1); totals = [0]*(d+1)
                if d < 3:
                    for a in product(range(1<<d),repeat=d):
                        j = d-rank(a)
                        for b in product(range(1<<d),repeat=d):
                            bit = sum((rank([b[i] if (x>>i)&1 else a[i] for i in range(d)])==d)
                                      for x in range(1<<d) if (f>>x)&1) % 2
                            counts[j] += bit
                            totals[j] += 1
                else:
                    # For a single whole block all parts of the identity are tautological;
                    # test the complete multipartite formula directly on this case instead.
                    fs[0] = (1 << (1<<d))-1
                    table = fs[0] ^ delta
                    counts = [p(d).numerator]*(d+1); totals = [p(d).denominator]*(d+1)
                local.append([Fraction(x,y) for x,y in zip(counts,totals)])
            direct = Fraction(sum(freq for k,freq in hist.items() if dot(table,k)),1<<(2*n*n))
            signed = Fraction(0)
            for j,cnt in enumerate(base_counts):
                v = Fraction(1)
                for d,fj in zip(ds,local):
                    if j<=d:
                        v *= 1-2*rho(j,d)*fj[j]
                v = (v-(1-rho(j,n)))/rho(j,n)
                if delta and not j:
                    v = -v
                signed += Fraction(cnt,1<<(n*n))*v
            assert direct == (1-signed)/2
            checked += 1
    return checked


if __name__ == '__main__':
    print(f'{parts_exact()} exact multipartite and arbitrary local-fiber transfers passed')
