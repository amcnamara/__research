"""Binary degree-two and degree-three tests in the parity coordinates of cubic triples.

Return every indexed cover under a checked rank condition. None means outside.
"""
from itertools import combinations

from semilinear_shift_grouping import solver
from three_shore_exact_covers_from_equal_kernel_columns import kernel_signatures
from visible_sharing import kernel_basis


def bits(x):
    while x:
        b = (x & -x)
        yield b.bit_length()-1
        x ^= b


def cubic(T, q, pin=(), cap=3, log=None, max_free=36):
    """Select all listed pins, close at the requested degree and split evaluations."""
    if cap not in (2, 3) or any(not 0 <= i < len(T) for i in pin):
        raise ValueError("degree or choice out of range")
    if log is None:
        log = []
    rows, V, d = kernel_signatures(T,q)
    if d > max_free:
        log.append(("outside",d))
        return None
    mons = [sum(1<<i for i in S) for r in range(cap+1) for S in combinations(range(d),r)]
    upto = sum(1 for m in mons if m.bit_count()<cap)
    pos = {m:i for i,m in enumerate(mons)}
    prod = [[1<<pos[m | (1<<j)] for m in mons[:upto]] for j in range(d)]
    piv, queue = {}, []

    def insert(r):
        while r:
            k = r.bit_length()-1
            if k not in piv:
                if k < upto: queue.append(r)
                piv[k] = r
                break
            r ^= piv[k]

    def val(u):
        while u:
            if (k:=u.bit_length()-1) not in piv:
                return False
            u ^= piv[k]
        return True

    def mul(r,f):
        out = r if f&1 else 0
        for j in bits(f>>1):
            for i in bits(r):
                out ^= prod[j][i]
        return out

    X = [1 | (v<<1) for v in V]
    for e in pin:
        insert(X[e]^1)
    for R in rows:
        for i,j in combinations(R,2):
            insert(mul(X[i],X[j]))
    for row in queue:
        for f in prod:
            out=0
            for i in bits(row):
                out ^= f[i]
            insert(out)
            if val(1): break
        if val(1): break
    log.append(("closure",d,len(mons),len(piv),len(queue),val(1)))
    if val(1):
        return []
    log.append(("forced",[i for i,x in enumerate(X) if val(x^1)],
                          [i for i,x in enumerate(X) if val(x)]))
    # On the orthogonal space, restriction to lower monomials must be injective.
    if len(mons)-len(piv) != upto-len(queue):
        return None
    states = {0: kernel_basis(piv.values(),len(mons))}
    low = (1<<upto)-1
    cost = 0
    for j, f in enumerate(prod):
        new = {}
        for path, basis in states.items():
            shift = [sum(1<<i for i,mon in enumerate(f) if mon&w) for w in basis]
            for b in range(2):
                cols = [y ^ (w&low if b else 0) for w,y in zip(basis,shift)]
                Z = []
                for t in solver(cols)[1]:
                    v = 0
                    for a in bits(t):
                        v ^= basis[a]
                    Z.append(v)
                cost += 1
                if Z:
                    new[path | (b<<j)] = Z
        assert sum(map(len,new.values())) <= sum(map(len,states.values()))
        states = new
    out = []
    for path in states:
        J = {i for i,x in enumerate(V) if not (x&path).bit_count()%2}
        if set(pin)<=J and all(len(J.intersection(row))==1 for row in rows):
            out.append(J)
    log.append(("children",cost,len(states),len(out)))
    return out
