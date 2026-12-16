"""What the inverse of a decoded interference step actually returns.

The public binary rows on signed one-hot words are pulled back to three
nonzero pairs. Physical amplitudes retain both the old label and all work.
Enumeration is deliberate, including the hidden cost in one extension.
"""
from itertools import product
from random import Random
from collections import Counter
from math import sqrt

import numpy as np

from charging_free_extensions_to_orient_public_signed_clauses import rank, violated
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify


def walsh(n):
    return np.array([[1-2*parity(x&y) for y in range(n)] for x in range(n)])/sqrt(n)


def close(a,b):
    assert np.max(np.abs(a-b)) < 1.e-9


def norm(x):
    return np.vdot(x,x).real


def apply(rows,x):
    return sum(parity(h&x)<<i for i,h in enumerate(rows))


class Case:
    def __init__(self,k,m,seed,singular):
        rng = Random(seed)
        self.k,self.m,self.Q,self.N = k,m,1<<m,4**k
        self.signs = rng.getrandbits(3*k)
        self.clauses = [tuple(((-1)**(b ^ (self.signs >> (3*i+j)&1)))*(3*i+j+1)
                             for j,b in enumerate(z))
                        for i in range(k) for z in product(range(2),repeat=3) if sum(z)!=1]
        self.printed = [self.lift(x) for x in range(self.N)]
        self.good = [x for x,v in enumerate(self.printed)
                     if not any(violated(c,v) for c in self.clauses)]
        assert self.good == [x for x in range(self.N) if all(x>>(2*i)&3 for i in range(k))]
        assert len(self.good) == 3**k
        self.lam = (7/3)**k
        counts = Counter(x^y for x in self.good for y in self.good)
        close(sum(a*a for a in counts.values())/len(self.good)**2,self.lam)
        while True:
            raw = [rng.getrandbits(3*k) for _ in range(m)]
            rows = [sum(parity(h & (self.printed[0]^self.printed[1<<i]))<<i
                        for i in range(2*k)) for h in raw]
            if rank(rows) == m:
                break
        if singular:
            raw[-1],rows[-1] = raw[0],rows[0]
        self.raw,self.rows = raw,rows
        self.offset = apply(raw,self.printed[0])
        self.h = np.array([apply(rows,x) for x in range(self.N)])
        assert all(self.h[x] ^ self.offset == apply(raw,v) for x,v in enumerate(self.printed))
        self.c = np.array([sum_xor(h for i,h in enumerate(rows) if j>>i&1)
                           for j in range(self.Q)])
        self.F = walsh(self.N)
        self.H = walsh(self.Q)
        self.legal = np.zeros(self.N,dtype=bool)
        self.legal[self.good] = True
        self.hit = self.legal[:,None] & (self.h[:,None] == np.arange(self.Q))
        self.occ = self.hit.sum(axis=0)
        self.singular = singular
        if singular:
            return
        chart = rows[:]
        for i in range(2*k):
            if rank(chart+[1<<i]) > len(chart):
                chart.append(1<<i)
        self.names = [apply(chart,x) for x in range(self.N)]
        self.inv = np.argsort(self.names)
        self.eta = [apply([int(v) for v in self.inv[1<<np.arange(m)]],y)
                    for y in range(self.N)]
        self.t = [apply([int(v) for v in self.inv[1<<np.arange(m,2*k)]],y)
                  for y in range(self.N)]
        assert all(parity(y&x) == parity((self.eta[y]+(self.t[y]<<m))&self.names[x])
                   for x in range(self.N) for y in range(self.N))

    def lift(self,x):
        # u,v are nonzero jointly. (1+u,1+v,1+u+v) has weight one.
        return self.signs ^ sum((7 ^ (5*(x>>(2*i)&1)) ^ (6*(x>>(2*i+1)&1))) << (3*i)
                                for i in range(self.k))

    def lookup(self):
        # No supplied solution. The zero offset deliberately gets free word zero.
        return [next((z for z in range(self.N//self.Q) if self.legal[self.inv[b+z*self.Q]]),0)
                if b else 0 for b in range(self.Q)]

    def trials(self,mask):
        body = HashBody(3*self.k,self.clauses)
        tags = [parity(body.field.tag(x,body.t)&mask) for x in self.printed]
        scored = np.zeros_like(self.hit)
        bins = Counter()
        for b in range(self.Q):
            act = [(h<<1) ^ ((b^self.offset)>>i&1) for i,h in enumerate(self.raw)]
            choices = np.flatnonzero(self.hit[:,b])
            x = self.printed[choices[0]] if len(choices) else self.printed[0]
            for z in range(2):
                history = body.history(self.m,4,act+[0]*(body.q-1-self.m),mask,z)
                signs = {tags[i]^z for i in choices}
                bins["dead" if not signs else "mixed" if len(signs)==2 else str(min(signs))] += 1
                for j,trial in enumerate(public_rows(body,None,history)):
                    ok = verify(body, history,j,trial,body.complete(history,j,[x]))
                    assert ok == bool(len(choices) and j==tags[choices[0]]^z)
                    bins["calls"] += 1
                if len(signs)==1:
                    scored[choices,b] = True
        return scored,dict(bins)


def sum_xor(values):
    out = 0
    for x in values:
        out ^= x
    return out


def extension(c,mode,rng):
    N,Q = c.N,c.Q
    if mode == "random":
        A = rng.normal(size=(N,Q,Q))+1j*rng.normal(size=(N,Q,Q))
        return np.linalg.qr(A)[0]
    if mode == "classical":
        return np.array([np.eye(Q)[np.arange(Q)^r] for r in rng.integers(Q,size=N)])
    if mode == "reflection":
        # Rotate a general distribution by one Householder reflection.
        x = rng.random((N,Q))
        x /= np.linalg.norm(x,axis=1)[:,None]
        x[:,0] -= 1
        x /= np.linalg.norm(x,axis=1)[:,None]
        return np.eye(Q)-2*x[:,:,None]*x[:,None,:]
    if mode == "nothing":
        return np.tile(c.H,(N,1,1))
    assert not c.singular and mode in ("section","lookup")
    labels = c.lookup() if mode == "lookup" else [0]*Q
    return np.array([c.H[np.arange(Q)^r]*[1-2*parity(t&z) for z in labels]
                     for r,t in zip(c.eta,c.t)])


def direct(c,alpha,U,drop_inverse):
    # Use the computational label basis. Never discard a bad answer.
    Q = c.Q
    out = np.zeros((c.N,Q,Q,Q),complex)  # y,R,work,b
    rev = U.conj().transpose(0,2,1)
    for y in range(c.N):
        before = alpha[c.c ^ y][:,None]*c.H
        mid = before[:,None,:]*U[y,None,:,0,None]
        for r in range(Q):
            out[y,:,r,:] = mid[np.arange(Q)^r,r,:]
        if not drop_inverse:
            out[y] = rev[y] @ out[y]
    return out


def check(c,alpha,U,drop_inverse,scored):
    N,Q = c.N,c.Q
    close(U.conj().transpose(0,2,1) @ U,np.eye(Q))
    out = direct(c,alpha,U,drop_inverse)
    close(np.sum(abs(out)**2,axis=(0,1,2)),np.ones(Q))
    # a_hat(y,R,work,s), using the average transform in b.
    a = out @ c.H / sqrt(Q)
    coef = np.sum(np.sum(abs(a),axis=3)**2)
    # Exact absolute column-overlap cost of the inverse on the clean input.
    after = (np.eye(Q) if drop_inverse else U.conj()) * U[:,:,[0]]
    cost = np.sum(np.sum(abs(after),axis=1)**2,axis=1)
    assert 1-1.e-9 <= coef <= max(cost)+1.e-9
    assert max(cost-np.sum(abs(U[:,:,0]),axis=1)**2) < 1.e-9
    for y in range(N):
        for s in range(Q):
            close(a[y,:,:,s],after[y,s^np.arange(Q),:]*alpha[c.c[s]^y]/sqrt(Q))
    physical = (c.F @ out.reshape(N,-1)).reshape(out.shape)
    acc = np.sum(abs(physical)**2,axis=(1,2))
    p = acc[c.hit].sum()/Q
    q = acc[scored].sum()/Q
    assert q <= p+1.e-9 and p*p <= coef*c.lam/Q+1.e-9
    # Repeat the full dual fourth-moment estimate separately on every work
    # component. Here rows (R,work) vary too.
    good = physical * scored[:,None,None,:]
    dual = (c.F @ good.reshape(N,-1)).reshape(out.shape) @ c.H / sqrt(Q)
    by = np.sum(abs(good)**2,axis=(0,3))/Q
    den = np.sum(abs(a)**2,axis=(0,3))
    l1 = np.sum(abs(a),axis=(0,3))
    val4 = np.sum(abs(dual)**4,axis=(0,3))
    assert np.max(val4-c.lam*by*by/(N*Q)) < 1.e-9
    assert np.max(by**4-val4*l1*l1*den) < 1.e-9
    close(np.sum(dual.conj()*a,axis=(0,3)),by)
    return acc,np.array([coef,max(cost),p,q])


def main():
    rng = np.random.default_rng(903)
    tested = 0
    for k,m,sg in ((2,3,False),(3,4,False),(3,4,True)):
        c = Case(k,m,401+k,sg)
        N,Q = c.N,c.Q
        scored,bins = c.trials(193)
        print("k m singular",k,m,sg, "offset",c.offset,"occupancy",list(map(int,c.occ)),bins)
        emit = {"ordinary":c.F@c.legal/sqrt(3**k),
                "flat":np.ones(N)/sqrt(N),
                "arbitrary":rng.normal(size=N)+1j*rng.normal(size=N)}
        for mode in ("classical","reflection","random","nothing","section","lookup"):
            if sg and mode in ("section","lookup"):
                continue
            U = extension(c,mode,rng)
            if mode in ("section","lookup"):
                close(U[:,:,0],extension(c,"nothing",rng)[:,:,0])
            for name,alpha in emit.items():
                alpha = alpha/np.linalg.norm(alpha)
                for drop in (True,False):
                    acc,v = check(c,alpha,U,drop,scored)
                    tested += 1
                    if drop or mode=="classical":
                        close(v[:2],np.ones(2))
                    if mode=="reflection":
                        assert v[1] <= 9+1.e-9
                    if name == "flat" and mode in ("section","lookup","nothing"):
                        target = np.zeros_like(acc)
                        if mode=="nothing" or drop:
                            target[0,:] = 1
                        else:
                            labels = c.lookup() if mode=="lookup" else [0]*Q
                            for b,z in enumerate(labels):
                                target[c.inv[b+Q*z],b]=1
                        close(acc,target)
                        if not drop:
                            close(v[:2],np.array([Q,Q]))
                    if not drop and (name=="flat" or mode=="classical" and name=="ordinary"):
                        print(mode,name,"L2 bound p forced",np.round(v,8).tolist())
    print("whole-circuit checks",tested)


if __name__=="__main__":
    main()
