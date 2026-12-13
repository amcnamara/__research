"""Compute a stable subspace of the next-to-last public Boolean degree.

Monomial supports and assignments are masks. A polynomial at the outer
interface is the set of its nonzero monomials over F2. No prior assignment
or promise on the number of solutions is used.
"""

from itertools import combinations

from surviving_public_selector_monomials import bits,apply


def indexbits(z):
    for b in bits(z):
        yield b.bit_length()-1


def insert(rows,c):
    while c:
        i = c.bit_length()-1
        if i not in rows:
            rows[i]=c
            return i
        c ^= rows[i]
    return None


def normal(rows,c):
    out = 0
    while c:
        i = c.bit_length()-1
        if i in rows:
            c ^= rows[i]
        else:
            out |= 1<<i
            c ^= 1<<i
    return out


def nullspace(eqs,size):
    free = sorted(set(range(size))-eqs.keys())
    basis = []
    for j in free:
        x = 1<<j
        for i in sorted(eqs):
            x |= ((eqs[i]&x).bit_count()%2)<<i
        basis.append(x)
    return free,basis


def operators(n,d,eqs):
    if not 1<=d<=n:
        raise ValueError("degree")
    terms = [sum(1<<j for j in part)
             for k in range(d+1) for part in combinations(range(n),k)]
    pos = {v:i for i,v in enumerate(terms)}
    cut = next(i for i,v in enumerate(terms) if v.bit_count()==d)
    rows = {}
    todo = [sum(1<<pos[x] for x in set(f)) for f in eqs]

    def shift(c,j):
        y = 0
        for i in indexbits(c):
            y ^= 1<<pos[terms[i]|(1<<j)]
        return y

    # Low-degree pivots span the intersection with the earlier filtration.
    # Closing each new low pivot suffices for the multiplication maps.
    while todo:
        i = insert(rows,todo.pop())
        if i is not None and i<cut:
            todo.extend(shift(rows[i],j) for j in range(n))
    basis = [v for i,v in enumerate(terms) if i not in rows]
    b = sum(u.bit_count()<d for u in basis)
    relabel = {pos[v]:i for i,v in enumerate(basis)}
    cache = {}
    def reduce(u):
        if u not in cache:
            v = normal(rows,1<<pos[u])
            cache[u] = sum(1<<relabel[i] for i in indexbits(v))
        return cache[u]
    cols = [[reduce(v|(1<<j)) for v in basis[:b]] for j in range(n)]
    return basis,b,cols


def invariant(basis,b,cols):
    # Annihilate all top components and each subsequent pullback.
    blocked = {}
    stack = [1<<j for j in range(b,len(basis))]
    transposed = []
    for M in cols:
        T = {}
        for i,c in enumerate(M):
            for j in indexbits(c):
                T[j] = T.get(j,0)|(1<<i)
        transposed.append(T)
    while stack:
        f = stack.pop()
        if insert(blocked,f) is None:
            continue
        for T in transposed:
            y = 0
            for j in indexbits(f):
                y ^= T.get(j,0)
            if y:
                stack.append(y)
    free,W = nullspace(blocked,len(basis))
    actions = []
    for M in cols:
        C = []
        for v in W:
            y = apply(M,v)
            z = sum(((y>>j)&1)<<i for i,j in enumerate(free))
            assert y==apply(W,z)
            C.append(z)
        actions.append(C)
    return W,actions


def spectrum(k,actions):
    # Nonzero left solutions suffice. There need not be a constant in W.
    live = {0:{}} if k else {}
    widths = [len(live)]
    for j,M in enumerate(actions):
        nxt = {}
        for z,restrictions in live.items():
            for bit in (0,1):
                rows = dict(restrictions)
                for i,c in enumerate(M):
                    insert(rows,c^(bit<<i))
                    if len(rows)==k:
                        break
                if len(rows)<k:
                    nxt[z|(bit<<j)] = rows
        live = nxt
        assert len(live)<=k
        widths.append(len(live))
    return sorted(live),widths


def evaluate(f,z):
    return sum((x&z)==x for x in f)%2


def search(n,d,eqs):
    eqs = tuple(map(frozenset,eqs))
    basis,b,cols = operators(n,d,eqs)
    W,actions = invariant(basis,b,cols)
    polys = [{basis[i] for i in indexbits(w)} for w in W]
    leaves,widths = spectrum(len(W),actions)
    verified = [z for z in leaves if all(not evaluate(f,z) for f in eqs)]
    return verified,dict(basis=len(basis),prior=b,closed=polys,
                         widths=widths,leaves=leaves,contradiction=not basis)


def isolation(n,t):
    # (x_i + t_i) (1 + sum_j (x_j + t_j)) at each i.
    p = {1<<j for j in range(n)}
    if t.bit_count()%2==0:
        p.add(0)
    for j in range(n):
        f = p.copy() if t>>j&1 else set()
        for u in p:
            f.symmetric_difference_update([u|(1<<j)])
        yield f
