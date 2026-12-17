"""Graph and product dimension tests for the measured pair comparison."""
from itertools import combinations
from random import Random
from ranks_of_the_quadratic_checks_up_to_a_first_failure import rank


def vertices(x):
    while x:
        bit = x & -x
        yield bit.bit_length()-1
        x -= bit


def blank(n, seed, h):
    rng = Random(seed)
    available = list(combinations(range(n),2))
    rng.shuffle(available)
    reserve = frozenset(available[:h])
    G = [0]*n
    H = [0]*n
    for u,v in available:
        if (u,v) not in reserve and not rng.getrandbits(1):
            continue
        H[u] |= 1<<v
        H[v] |= 1<<u
        if (u,v) not in reserve:
            G[u] |= 1<<v
            G[v] |= 1<<u
    return G,H


def pointed(G,H):
    return all(G[i] & ~H[j] & ~(1<<j)
               for i in range(len(G)) for j in range(len(G)) if i!=j)


def endomorphism(G,H,bijective):
    n = len(G)

    def extend(mask, seen, table, images, moved):
        if mask==0:
            return tuple(images) if moved else None
        i = min(vertices(mask),key=lambda x:(table[x].bit_count(),-G[x].bit_count()))
        for j in vertices(table[i] & ~(seen if bijective else 0)):
            D = list(table)
            for v in vertices(G[i]&mask):
                D[v] &= H[j]
                if not D[v]:
                    break
            else:
                images[i]=j
                res = extend(mask^(1<<i), seen|(1<<j), D, images, moved or i!=j)
                if res is not None:
                    return res
        return None

    mask = (1<<n)-1
    ret = extend(mask,0,[mask]*n,[-1]*n,False)
    if ret is not None:
        assert any(i!=j for i,j in enumerate(ret))
        assert all(H[ret[i]]>>ret[j]&1 for i,j in combinations(range(n),2) if G[i]>>j&1)
        assert not bijective or len(set(ret))==n
    return ret


def monomial_test():
    n = 4
    order = sorted(range(1<<n),key=lambda v:(v.bit_count(),v))
    cubes = {v:sum(1<<x for x in order if x&v==v) for v in order}
    products = [m for m in order if m.bit_count()==2]
    count = tight = h = 0
    for S in range(1,1<<(1<<n)):
        pivots = {}
        leading = []
        for m in order:
            v = cubes[m] & S
            while v:
                i = v.bit_length()
                if i not in pivots:
                    pivots[i] = v
                    break
                v ^= pivots[i]
            else:
                leading.append(m)
        assert len(pivots)==S.bit_count()
        assert all(m|j in leading for m in leading for j in (1,2,4,8))
        missing = [x for x in leading if x.bit_count()==2]
        lost = len(products)-rank(cubes[x]&S for x in products)
        assert lost <= len(missing)
        # Repeat for a linearly independent family of mixed products.
        mixed = [cubes[3]^cubes[6],cubes[5]^cubes[9],cubes[10],cubes[12]]
        assert len(mixed)-rank(x&S for x in mixed) <= lost

        support = 0
        for m in missing:
            if not support&m:
                support |= m
        pairs = support.bit_count()//2
        assert pairs*2*n >= lost
        assert S.bit_count()*4**pairs <= (1<<n)*3**pairs
        count += int(lost>0)
        tight += int(lost>0 and S.bit_count()*4**pairs==(1<<n)*3**pairs)
        h += int(lost>0 and pairs==2)
    print("all subsets, positive loss, two disjoint exclusions, tight",
          (1<<(1<<n))-1,count,h,tight)


def graphs():
    for seed in (17,123):
        G,H = blank(15,seed,1)
        assert pointed(G,H)
        assert endomorphism(G,H,True) is None
        h = endomorphism(G,H,False)
        assert (h is None)==(seed==123)
        print("reserved edge, seed, nonidentity homomorphism",1,seed,h)


if __name__=="__main__":
    graphs()
    monomial_test()
