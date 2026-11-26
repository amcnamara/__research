"""Finite checks for simultaneous dual coordinates and leaves with affine readouts."""
from collections import Counter
from itertools import combinations, product
from random import Random


def dot(v,x):
    return (v&x).bit_count() % 2


def span(vectors):
    S = {0}
    for v in vectors:
        S |= {s^v for s in S}
    return S


def common_basis(flats):
    weights = Counter(v for L in flats for v in L)
    B = []
    seen = {0}
    for v in sorted(weights,key=lambda v:(-weights[v],v)):
        if v not in seen:
            B.append(v)
            seen |= {s^v for s in seen}
    deficit = sum(len(L).bit_length() for L in flats) - sum(weights[v] for v in B)
    return B,deficit


def closed_sets(imp, conflicts, forbidden, charges, k):
    n = len(imp)
    reach = [q | 1 << i for i,q in enumerate(imp)]
    for i in range(n):
        reach = [q|reach[i] if q>>i&1 else q for q in reach]
    components = sorted(set(reach))
    out = set()
    for j in range(min(k,len(components))+1):
        for chosen in combinations(components,j):
            word = 0
            for q in chosen:
                word |= q
            if word&forbidden or any(word&pair==pair for pair in conflicts):
                continue
            out.add(sum(dot(q,word)<<i for i,q in enumerate(charges)))
    return out


def compatibility_tests(rng):
    totals = Counter()
    for n in range(2,6):
        full = range(1,1<<n)
        exhaustive_bases = ([B for B in combinations(full,n) if len(span(B))==1<<n]
                            if n<=4 else None)
        for _ in range(60):
            planted = [1<<i for i in range(n)]
            for j in range(3*n):
                a,b = rng.sample(range(n),2)
                planted[a] ^= planted[b]
            random_case = rng.randrange(2)
            flats = []
            points = []
            for j in range(rng.randrange(2,9)):
                basis = rng.sample(full if random_case else planted,1+rng.randrange(2))
                flats.append(span(basis)-{0})
                points.append(rng.randrange(1 << n))
            output,deficit = common_basis(flats)
            if not random_case:
                assert not deficit
            if exhaustive_bases is not None:
                value = max(sum(len(set(B)&L) for L in flats) for B in exhaustive_bases)
                assert sum(len(L).bit_length() for L in flats) - value == deficit
            loss = sum(len(L&set(output)) < len(L).bit_length() for L in flats)
            assert loss <= deficit
            exact = set()
            recognized = set()
            for x in range(1 << n):
                if all(any(dot(v,x^p) for v in L) for L,p in zip(flats,points)):
                    exact.add(x)
                if not deficit and all(any(dot(v,x^p) for v in L&set(output))
                                       for L,p in zip(flats,points)):
                    recognized.add(x)
            if not deficit:
                assert exact == recognized
            totals['compatible' if not deficit else 'positive deficit'] += 1
    return dict(totals)


def affine_readout_tests(rng):
    cases = targets = 0
    for n in range(2,10):
        for _ in range(65):
            imp = [0]*n
            conflicts = set()
            forbidden = 0
            for j in range(n+2):
                a,b = rng.sample(range(n),2)
                draw = rng.randrange(10)
                if draw < 5:
                    imp[a] |= 1 << b
                elif draw < 9:
                    conflicts.add((1 << a)|(1 << b))
                else:
                    forbidden |= 1 << a
            k = rng.randrange(4)
            charges = [rng.randrange(1 << n) for j in range(k)]
            exhaustive = set()
            for word in range(1 << n):
                if word&forbidden or any((word&pair)==pair for pair in conflicts):
                    continue
                if all(not(word>>a&1) or not (imp[a]&~word) for a in range(n)):
                    exhaustive.add(sum(dot(q,word)<<i for i,q in enumerate(charges)))
            assert exhaustive == closed_sets(imp,conflicts,forbidden,charges,k)
            cases += 1
            targets += len(exhaustive)
    return cases,targets


def star_tests(rng):
    cases = gates = 0
    for center in range(1,6):
        for leaves in range(1,6):
            for _ in range(10):
                edge = []
                for i in range(leaves):
                    dim = rng.randrange(1,4)
                    rows = [rng.randrange(1<<center) for j in range(dim)]
                    fixed = rng.randrange(1<<dim)
                    rhs = rng.randrange(1<<dim)&fixed
                    spins = [x for x in range(1<<dim) if x&fixed==rhs]
                    edge.append((rows,spins))
                for y in range(1<<center):
                    for rows,spins in edge:
                        phi = sum(dot(r,y)<<h for h,r in enumerate(rows))
                        bad = all(dot(phi,x) for x in spins)
                        base = spins[0]
                        assert bad == (bool(dot(phi,base)) and
                                       all(not dot(phi,x^base) for x in spins))
                cases += 1
    for a,b,c in product(range(2),repeat=3):
        rows = ((a,c),(1^a,c^b))
        private = all(any(not (L2^(z&L1)) for z in (0,1)) for L1,L2 in rows)
        coupled = all(not (L2&(1^L1)) for L1,L2 in rows)
        assert private == coupled == (c==(a&b))
        gates += 1
    return cases,gates


if __name__=='__main__':
    rng = Random(833)
    print('dual normal compatibility',compatibility_tests(rng))
    print('implication systems and exact attained parity images',affine_readout_tests(rng))
    print('private stars and AND-gate truth rows',star_tests(rng))
