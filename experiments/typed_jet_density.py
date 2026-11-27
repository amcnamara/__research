"""Direct determinant/word-frame comparison for branches/typed-jet-density.md."""
from itertools import combinations, permutations, product
from random import Random
from first_jet_density import combine, rank


def reducer(cols):
    piv = {}
    ker = []
    for i,c in enumerate(cols):
        x, v = c, 1 << i
        while x:
            j = x.bit_length()-1
            if j in piv:
                a,b = piv[j]
                x ^= a
                v ^= b
            else:
                piv[j] = x,v
                break
        if not x:
            ker.append(v)
    return piv,ker


def solve(piv,x):
    v = 0
    while x:
        a,b = piv[x.bit_length()-1]
        x ^= a
        v ^= b
    return v


def product_indices(alpha,beta):
    return tuple(x+y for x,y in zip(alpha,beta))


def sample(rng,m,s,k,T,d):
    h = m-k
    j = s+k-1
    allwords = [w for r in range(d+1) for w in product(range(T),repeat=r)]
    def index(w):
        return tuple(w.count(t) for t in range(T))
    monomials = set(map(index,allwords))
    zero = (0,) * T
    def times(f,g):
        result = set()
        for x in f:
            for y in g:
                z = product_indices(x,y)
                if z in monomials:
                    result ^= {z}
        return result
    types = [i % T for i in range(m)]
    masks = [sum(1 << i for i,t0 in enumerate(types) if t0 == t) for t in range(T)]
    A = [rng.randrange(1 << h) for i in range(m)]
    B = [rng.randrange(1 << h) for i in range(m)]
    piv,K = reducer(A)
    if len(K) != k:
        return None
    # Use a random basis and lifts. Zero detection is independent of this choice on the good event.
    for _ in range(8):
        if k > 1:
            a,b = rng.sample(range(k),2)
            K[a] ^= K[b]
    X = {(a,()):u for a,u in enumerate(K)}
    Y = {(a,()):(u,0) for a,u in enumerate(K)}
    for w in allwords[1:]:
        for a in range(k):
            z = X[a,w[1:]] & masks[w[0]]
            x = solve(piv,combine(B,z)) ^ combine(K,rng.randrange(1 << k))
            X[a,w] = x
            Y[a,w] = x,z
            assert combine(A,x) == combine(B,z)
    independent = rank(list(X.values())) == len(X)
    all_types = all(rank([x & mask for x in X.values()]) == len(X) for mask in masks)
    J0 = [rng.randrange(1 << j) for i in range(m)]
    J1 = [rng.randrange(1 << j) for i in range(m)]
    if s and rng.randrange(4) == 0:
        J0,J1 = [0]*m,[0]*m
    cores = {alpha:rng.randrange(4 if s else 2) for alpha in monomials}
    # The last 2s bottom positions form the core identity.
    def core_bottom(c):
        return c << (j-2*s) if s else 0
    bases = []
    for a in range(k):
        col = [set() for i in range(j)]
        for w in allwords:
            x,z = Y[a,w]
            v = combine(J0,x) ^ combine(J1,z)
            for i in range(j):
                if (v >> i) & 1:
                    col[i] ^= {index(w)}
        bases.append(col)
    def det(cols):
        total = set()
        for perm in permutations(range(j)):
            value = {zero}
            for i,c in enumerate(cols):
                value = times(value,c[perm[i]])
            total ^= value
        return total
    func = []
    for a in range(k):
        f = {}
        for alpha,c in cores.items():
            if c:
                cols = bases[:a]+bases[a+1:]
                if s:
                    cols = cols + [[{zero} if (core_bottom(c)>>i)&1 else set() for i in range(j)]]
                f[alpha] = det(cols)
        func.extend(sum(product_indices(beta,p) == alpha for alpha,terms in f.items() for beta in terms) % 2
                    for p in monomials)
    # Full original physical covector using direct rectangular minors for all deviation sets.
    total = 0
    for r in range(d+1):
        for I in combinations(range(m),r):
            c = cores[index(tuple(types[i] for i in I))]
            if not c:
                continue
            chosen = set(I)
            cols = [(B[i] | (J1[i]<<h)) if i in chosen else (A[i] | (J0[i]<<h)) for i in range(m)]
            if s:
                cols.append(core_bottom(c) << h)
            _,ker = reducer(cols)
            if len(ker) == 1:
                w = ker[0]
                mask = sum(1 << i for i in I)
                total ^= (w & ((1<<m)-1) & ~mask) ^ ((w & mask)<<m)
                if s and (w >> m):
                    total ^= c << (2*m)
    if independent:
        assert bool(total) == any(func)
    return independent,all_types,bool(total)


if __name__ == '__main__':
    rng = Random(89229)
    cases = [(16,0,1,2,2)]*70 + [(34,1,2,2,2)]*28 + [(16,0,1,1,3)]*15
    full = projected = zero = tested = 0
    for params in cases:
        ans = sample(rng,*params)
        if ans is None:
            continue
        indep,local,nonzero = ans
        full += indep
        projected += local
        zero += indep and not nonzero
        tested += 1
    assert full and projected and zero
    print(f'{tested} surjective samples; {full} independent word frames; {projected} full type restrictions; '
          f'{zero} directly confirmed zero covectors')
