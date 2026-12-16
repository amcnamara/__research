"""Two clean-mask readings, separated by an actual inverse and an offset change.

The small replay contracts every mask fiber and both measured outputs.
The larger tests are rank tests on the actual tower and affine histories.
"""
from itertools import product
from random import Random
from math import sqrt
import numpy as np

from charging_free_extensions_to_orient_public_signed_clauses import rank, violated
from pricing_the_clean_inverse_on_the_original_forced_hash import masks
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody, parity
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify


def same(x,y):
    assert np.max(np.abs(np.subtract(x,y))) < 1e-10


def xor(xs):
    a = 0
    for x in xs:
        a ^= int(x)
    return a


def formula(n,gauge,lock=False):
    clauses = []
    for i in range(0,n,3):
        for bits in product(range(2),repeat=3):
            if lock and i:
                good = len(set(bits)) == 1
            else:
                good = sum(bits) % 2 == 0
            if not good:
                clauses.append(tuple((-1)**(bit ^ (gauge >> (i+j)&1))*(i+j+1)
                                     for j,bit in enumerate(bits)))
    return clauses


def walsh(n):
    return np.array([[1-2*parity(x&y) for y in range(n)] for x in range(n)])


def sample():
    # All work operations below use one qubit plus reversible preprocessing.
    n = 6
    c = HashBody(n,formula(n,43,True))
    words = [x for x in range(1<<n) if c.verified(x)]
    assert len(words) == 8
    tags = [c.field.tag(x,c.t) for x in words]
    mask = masks(tags,c.D)
    K = len(mask)
    assert K == 256 and c.t >= len(words)
    gram = walsh(K)
    obs = []
    trials = 0
    for m in range(1,5):
        Q = 1<<m
        rows = [1,2,8,3][:m]
        sig = [sum(parity(x&r)<<i for i,r in enumerate(rows)) for x in words]
        live = [sum(1<<i for i,h in enumerate(sig) if h == b) for b in range(Q)]
        assert all(h.bit_count() <= 4 for h in live)
        labels,fees,groups = [],[],[]
        for b,h in enumerate(live):
            labels.append([u for u in range(K) if not u&~h and parity(u)])
            for u in labels[-1]:
                code = xor(tags[j] for j in range(8) if u>>j&1)
                assert c.field.unpack(code,c.t) == [x for j,x in enumerate(words) if u>>j&1]
            allowed = [w for w in range(K) if h and w&h in (0,h)]
            fees.append(len(allowed)/K)
            assert fees[-1]*len(labels[-1]) == int(bool(h))
            groups.append(set(allowed))
            # Numbered body on four masks per bucket, including flexible and dead.
            acts = [(r<<1) ^ (b>>i&1) for i,r in enumerate(rows)] + [0]*(c.q-1-m)
            for pat,z in product([0,K-1,85,153], [0,1]):
                seed = c.history(m,4,acts,mask[pat],z)
                for j,trial in enumerate(public_rows(c,None,seed)):
                    i = next((i for i,k in enumerate(sig) if k == b),0)
                    ok = verify(c,seed,j,trial,c.complete(seed,j,[words[i]]))
                    assert ok == bool(h and (pat>>i&1)^z == j)
                    trials += 1

        # Majority on live tags, ties by first word. Ignore the mask on dead histories.
        sign = np.empty((Q,K),float)
        for b,h in enumerate(live):
            for w in range(K):
                val = h.bit_count() - 2*(w&h).bit_count()
                sign[b,w] = np.sign(val) if val else 1-2*parity(w & (h & -h))
        theta = np.exp(1j*np.pi/4)
        H = walsh(2)/sqrt(2)
        M = H @ np.diag([1,theta]) @ H
        X = np.array([[0,1],[1,0]])
        Z = np.diag([1,-1])
        # Both extensions have the same prepared state, including phase.
        for extension in range(2):
            U = np.empty((Q,K,2,2),complex)
            for b,w in product(range(Q),range(K)):
                right = Z if extension and parity(b) else np.eye(2)
                for z in range(2):
                    left = X if (sign[b,w] < 0) ^ bool(z) else np.eye(2)
                    R = left @ M @ right
                    same(R[:,0],left @ M[:,0])
                    V = (-1)**z * R.conj().T @ Z @ R
                    if z:
                        same(U[b,w],V)
                    else:
                        U[b,w] = V
            same(U[:,:,0,0],sign/sqrt(2))
            alpha = U[:,:,0,0] @ gram / K
            p = np.array([sum(abs(alpha[b,i])**2 for i in labels[b]) for b in range(Q)])
            same(p,[.5*bool(h) for h in live])
            avg = np.dot(fees,p)/Q
            J = np.zeros((Q,Q))
            inner = np.zeros((Q,Q))
            shortcut = np.zeros((Q,Q))
            for b,d in product(range(Q),repeat=2):
                # V_d V_b^*: the intermediate work need not be clean.
                v = U[d] @ U[b].conj().transpose(0,2,1)
                moves = gram @ v[:,0,0] / K
                # A comparison that incorrectly resets the work for free.
                cut = gram @ (U[d,:,0,0]*U[b,:,0,0].conj()) / K
                # Both externally forced on the SAME external mask.
                joint = len(groups[b] & groups[d])/K
                assert joint >= fees[b]*fees[d]
                if b != d:
                    same(joint,fees[b]*fees[d])
                for a,t in product(labels[b],labels[d]):
                    amplitude = alpha[b,a]*moves[a^t]
                    inner[b,d] += fees[b]*fees[d]*(amplitude*alpha[d,t].conj()).real
                    if b != d:
                        J[b,d] += joint*abs(amplitude)**2
                        shortcut[b,d] += joint*abs(alpha[b,a]*cut[a^t])**2
                if b != d and parity(b^d) and extension:
                    same(J[b,d],0)
            assert inner.mean()+1e-10 >= avg**2
            bound = max(0,avg**2-avg/Q)**2/avg
            assert J.mean()+1e-10 >= bound
            one = np.mean([J[b,b^1] for b in range(Q)])
            obs.append((m,extension,avg,J.mean(),one,shortcut.mean(),bound))
            if m == 3:
                same(obs[-1][2:],[.5,3/16 if extension else 7/16,
                                   0 if extension else .5,7/64,9/128])
    print("small names",c.n,"mask bits",c.D,"patterns",K,"numbered trials",trials)
    for row in obs:
        print("width extension p joint flip1 reset bound",*(round(x,10) for x in row))


def tower(n,x,y):
    """Vectorization of the public tower multiplication."""
    if n == 1:
        return x & y
    h = n//2
    a,b = x&((1<<h)-1), x>>h
    c,d = y&((1<<h)-1), y>>h
    u,v = tower(h,a,c),tower(h,b,d)
    return (u ^ tower(h,1<<(h-1),v)) | ((tower(h,a^b,c^d)^u)<<h)


def powers(n,t,x):
    x = np.array(x,dtype=np.uint64)
    first = x
    step = tower(n,x,x)
    values = []
    for _ in range(t):
        values.append(first)
        first = tower(n,first,step)
    return np.array(values)


def affine(n):
    rng = Random(31+n)
    t = n.bit_length()**2-1
    f = Alphabet(n)
    r = f.degree
    gauge = rng.getrandbits(n)
    clauses = formula(n,gauge)
    # Full-rank supplied hash. Solutions read off the first two names per triple.
    slots = [i for i in range(n) if i%3 != 2]
    basis = [(1<<i) ^ (1<<(3*(i//3)+2)) for i in slots]
    assert rank(basis) == len(slots)
    def free(b):
        return xor(1<<i for j,i in enumerate(slots) if b>>j&1)
    def inv(b):
        return gauge ^ xor(t for j,t in enumerate(basis) if b>>j&1)
    def right(x):
        return sum((x>>i&1)<<j for j,i in enumerate(slots))
    if n < 16:
        labels = list(range(1<<len(slots)))
    else:
        labels = [rng.getrandbits(len(slots)) for _ in range(1536)]
    change = rng.randrange(1,1<<len(slots))
    legs = labels+[b^change for b in labels]
    words = [inv(b) for b in legs]
    for x,b in zip(words,legs,strict=True):
        assert (right(x)^right(gauge)) == b
        assert not any(violated(c,x) for c in clauses)
        assert free(right(x)) == x & free((1<<len(slots))-1)
    vals = powers(r,t,words)
    for j in [0,1,len(labels),len(words)-1]:
        assert 1+sum(int(z)<<(1+i*r) for i,z in enumerate(vals[:,j])) == f.tag(words[j],t)
    a,b = np.split(vals,2,axis=1)
    delta = a^b
    assert len(set(delta[0])) == 1
    assert rank(int(x^delta[1,0]) for x in delta[1]) == len(slots)-1
    keep = delta[3::2]
    rows = [sum(int(x)<<(r*i) for i,x in enumerate(y)) for y in keep.T]
    if n == 63:
        assert rank(x^rows[0] for x in rows) == len(keep)*r
    print("n rows free samples shift linear cubic selected dimension rank minweight",
          n,len(clauses),len(slots),len(rows),change,len(set(delta[0])),
          len(set(delta[1])),len(keep)*r,rank(x^rows[0] for x in rows),
          min(x.bit_count() for x in rows))


if __name__ == "__main__":
    sample()
    for names in [15,63]:
        affine(names)
