"""Keep only physical residual work. No offset, guessed word, or emitter input.

Small control on the actual signed trials and full word basis. The dense
contractions are diagnostics. The reference sampler in this experiment pays
for exhaustive search, including all dead right sides.
"""
from collections import Counter
from itertools import combinations, product
from math import sqrt
from random import Random

import numpy as np

from charging_free_extensions_to_orient_public_signed_clauses import (
    bit, parity, rank, scramble, violated)
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody

PAIRS = tuple(combinations(range(3), 2))
EPS = 1.e-10


def signed(names, bits):
    return tuple((-j if v else j) for j,v in zip(names,bits))


def raw(kind):
    cs = []
    for k, (i,j) in enumerate(PAIRS, 4):
        for a,b in product((0,1),repeat=2):
            cs.append(signed([i+1,j+1,k], [a,b,1-a*b]))
    if kind != "open":
        for t in product((0,1),repeat=3):
            if kind == "dead" or not any(t):
                cs.append(signed([1,2,3],t))
    return scramble(6, cs, 109)


def flat():
    cs = []
    for i,(u,v) in enumerate(PAIRS,4):
        for a,b in product((0,1),repeat=2):
            cs.append(signed([u+1,v+1,i],[a,b,1-a]))
    return scramble(6, cs, 170)


class Lift:
    """Parse the gates by degrees and the minority value at the output."""
    def __init__(self, cs):
        self.cs = cs
        degree = {i:sum(i in map(abs,c) for c in cs) for i in range(1,7)}
        self.base = sorted(i for i in degree if degree[i] > 4)
        assert len(self.base) == 3
        self.labels, self.products = {}, {}
        for i in range(1,7):
            if i in self.base:
                continue
            rows = [c for c in cs if i in map(abs,c)]
            a,b = sorted(set(map(abs,rows[0]))-{i})
            assert all(set(map(abs,c)) == {a,b,i} for c in rows)
            # Four forbidden local words. The exceptional output among
            # the forbidden rows labels the both-one argument.
            one = next(c for c in rows if sum((i in c) == (i in d) for d in rows) == 1)
            for j in a,b:
                self.labels.setdefault(j, int(-j in one))
                assert self.labels[j] == int(-j in one)
            self.labels[i] = int(i in one)
            self.products[a,b] = i
        assert len(self.products) == 3 and len(self.labels) == 6

    def extend(self, u):
        x = dict(u)
        for (a,b),j in self.products.items():
            x[j] = u[a]*u[b]
        return sum((x[i]^v^1) << (i-1) for i,v in self.labels.items())

    def recover(self, difference):
        if not difference:
            return None
        d = {i:bit(difference,i) for i in self.labels}
        i = next((j for j in self.base if d[j]), None)
        if i is None:
            return None
        u = {i:0}
        for j in self.base:
            if i != j:
                u[j] = d[self.products[tuple(sorted([i,j]))]] ^ d[j]
        x = self.extend(u)
        y = self.extend({i:u[i]^d[i] for i in self.base})
        if (x^y) != difference or any(violated(c,w) for c in self.cs for w in (x,y)):
            return None
        return frozenset([x,y])


def had(n):
    return np.array([[1-2*parity(i&j) for j in range(n)] for i in range(n)], float)


def full_chart(n, rng):
    rows = []
    while len(rows)<n:
        v = rng.randrange(1, 1 << n)
        if rank(rows+[v]) > len(rows):
            rows.append(v)
    use = [sum(parity(x&r) << i for i,r in enumerate(rows)) for x in range(1 << n)]
    return rows, list(np.argsort(use))


def size2(x):
    return float(np.vdot(x,x).real)


def normal(rng, shape):
    return rng.normal(size=shape)+1.j*rng.normal(size=shape)


def close(x,y):
    assert np.max(abs(x-y)) < EPS


def dilation(C):
    R,L = C.shape
    # Use a singular-value decomposition so that singular value one
    # gives exact complementary zeros in both blocks.
    A,s,B = np.linalg.svd(C,full_matrices=True)
    assert max(s) <= 1 + EPS
    a,c = np.ones(R), np.ones(L)
    a[:len(s)] = c[:len(s)] = np.sqrt(np.maximum(0, 1-s*s))
    U = np.block([[C,(A*a)@A.conj().T],[(B.conj().T*c)@B,-C.conj().T]])
    close(U.conj().T@U, np.eye(R+L))
    return U


def coherent(Q, D, which, visibility, rng):
    # Exhaustive, one lexical image per nonempty right side. The flag
    # for every absent side has norm zero in the retained component.
    psi = np.ones((D,Q),complex)/sqrt(Q*D)
    H = had(Q)/sqrt(Q)
    W = np.zeros((D,Q,Q),complex)
    for b in range(Q):
        y = next((z for z in range(D) if which[z*Q+b]),None)
        if y is not None:
            for t in range(D):
                W[t,b,:] = (1-2*parity(t&y))*H[b]
    if visibility != 1:
        # Complex input, rectangular postselection and changed singular
        # vectors. The failure environments must never be normalized away.
        psi = psi+.27*normal(rng,psi.shape)/sqrt(Q*D)
        psi /= np.linalg.norm(psi)
        left = np.linalg.qr(normal(rng,(Q,Q)))[0]
        for i in range(D):
            G = normal(rng,(Q,Q))
            W[i] = visibility*(left @ W[i])+(1-visibility)*G/np.linalg.norm(G,2)
        W = W[:,:max(1,Q-2)]
    return psi,W


def actual_turns(ops, char):
    # Prepare the free label t uniformly, apply the adjoint, keep its
    # true input, add the candidate difference phase, then replay.
    D,R,L = ops.shape
    F = had(D)/sqrt(D)
    Us = [dilation(c) for c in ops]
    returned = []
    for c in range(L):
        legs = np.zeros((D,R+L,R),complex)
        rejected = np.zeros((R,R),complex)
        for t,U in enumerate(Us):
            first = U.conj().T[:,:R]/sqrt(D)
            rejected += first[L:].conj().T @ first[L:]
            # Use the forward contraction only on the original input arm.
            legs[t] = U[:,:L] @ (char[c,:,None]*first[:L])
        out = np.einsum('jt,tkl->jkl',F,legs)
        all_arms = out.reshape((-1,R))
        close(all_arms.conj().T @ all_arms+rejected, np.eye(R))
        returned.append(out[:,:R,:])
    return np.stack(returned,axis=1).reshape((-1,R,R))

def affine_reader(Q,D,legal):
    """One affine section of the valid equations, computed by linear algebra.

    Input here is the truth table of the small flat. The section on its
    offset image extends linearly even to offsets with no valid solution.
    """
    table = list(map(int,np.flatnonzero(legal)))
    x0 = table[0]
    pivots = {}
    for x in table:
        u = x ^ x0
        while (b := u % Q):
            j = b.bit_length()-1
            if j not in pivots:
                pivots[j] = u
                break
            u ^= pivots[j]
    def section(b):
        x = x0
        for i in sorted(pivots,reverse=True):
            if ((x^b)>>i)&1:
                x ^= pivots[i]
        return x//Q
    base = section(0)
    index = [section(1 << i)^base for i in range(Q.bit_length()-1)]
    W = np.zeros((D,1,Q),complex)
    psi = np.zeros((D,Q),complex)
    for t in range(D):
        s = sum(parity(t&u)<<i for i,u in enumerate(index))
        W[t,0,s] = 1-2*parity(t&base)
        psi[t,s] = 1/sqrt(D)
    assert all(legal[section(b)*Q+b] == any(legal[b::Q]) for b in range(Q))
    return psi,W


def check(Q, sequence, good, tested, psi, W, lift, cleanup=False):
    D,R,L = W.shape
    assert L == Q
    N = Q*D
    F = had(N)
    T = np.hstack(W)/sqrt(D)
    assert np.linalg.norm(T,2) <= 1+EPS and abs(size2(psi)-1) < EPS
    v = (F*psi.ravel()[None,:]) @ T.T
    # Compare to a literal offset call followed by a Walsh transform.
    for b in range(Q):
        out = np.einsum("tij,tj->ti", W, psi*had(Q)[b])
        expected = had(D) @ out / sqrt(D)
        close(v[b::Q],expected)
        assert size2(expected) <= 1+EPS
    if cleanup:
        # A second, external use of b permits clean uncomputation.
        # Check actual retained work before and after this extra access.
        cleared = np.zeros_like(v)
        for x,row in enumerate(v):
            cleared[x] = row[np.arange(Q) ^ (x%Q)]
        close(cleared[:,1:],np.zeros_like(cleared[:,1:]))
        close(np.sum(abs(cleared)**2,axis=1), np.sum(abs(v)**2,axis=1))
    turn = np.array([(T*row)@T.conj().T for row in F])
    close(turn,actual_turns(W,had(Q)))
    eligible = np.flatnonzero(tested)
    p = size2(v[eligible])/Q
    potential = (v[eligible] @ T.conj())*F[eligible]
    overlap = potential.conj()@potential.T
    assert overlap.sum().real+EPS >= (Q*p)**2
    assert np.trace(overlap).real <= Q*p+EPS
    sigma = v[eligible].T@v[eligible].conj()
    val,V = np.linalg.eigh(sigma)
    counts = Counter(int(i^j) for i in eligible for j in eligible)
    energy = sum(a*a for a in counts.values())
    # Test every principal work projection using the spectrum of
    # unnormalized successful work. Include both basis rotations.
    for i in range(R):
        take = R-i
        score = val[i:].sum()/Q
        assert score**4 <= energy*take/Q**3+EPS
        if lift is not None:
            assert score**2 <= 3*take/Q+EPS
        assert size2(v[eligible] @ V[:,i:].conj())/Q <= score+EPS
    joint, true_guess = 0,0
    for i,x in enumerate(eligible):
        for j,y in enumerate(eligible):
            delta = x^y
            transition = turn[delta]@v[x]
            close(np.vdot(v[y],transition),overlap[j,i])
            if not delta:
                continue
            mass = size2(transition)/(Q*Q)
            joint += mass
            if lift is not None:
                assert lift.recover(sequence[delta]) == {sequence[x],sequence[y]}
                true_guess += mass/2
    if p*Q > 1:
        lower = (p*p-p/Q)**2/(p*len(eligible)/Q)
        assert joint+EPS >= lower
    else:
        lower = 0
    if lift is not None:
        # The actual decoder is not given x, b or the tested set.
        # Its guesses are the unordered endpoints of the observed
        # difference when they exist in the original formula.
        scored = 0
        for delta in range(1,N):
            options = lift.recover(sequence[delta])
            if options:
                for x in eligible:
                    if sequence[x] in options:
                        scored += size2(turn[delta]@v[x])/(2*Q*Q)
        assert scored + EPS >= true_guess
        actual = scored
        assert all(counts[d] <= 2 for d in range(1,N))
    else:
        actual = 0
    return np.array([p,joint,lower,actual,size2(v[good])/Q])


def raw_trials(body, rows, sequence, Q, which, mask):
    counts = Counter()
    m = Q.bit_length()-1
    for b in range(Q):
        active = [(row << 1) ^ (b >> i & 1) for i,row in enumerate(rows[:m])]
        full = active + [0]*(body.q-1-m)
        guesses = [i for i in range(b,64,Q) if which[i]]
        x = sequence[guesses[0]] if guesses else sequence[b]
        for z in (0,1):
            h = body.history(m,4,full,mask,z)
            signs = {z^parity(mask&body.field.tag(int(sequence[i]),body.t)) for i in guesses}
            answer = z^parity(mask&body.field.tag(int(x),body.t))
            for j, trial in enumerate(public_rows(body,None,h)):
                ok = verify(body,h,j,trial,body.complete(h,j,[int(x)]))
                assert ok == bool(guesses and j == answer)
                counts["trials"] += 1
            label = "empty" if not guesses else ("mixed" if len(signs) == 2 else f"forced{answer}")
            counts[label] += 1
    return dict(counts)


def main():
    rng = np.random.default_rng(307)
    checks = charges = 0
    # Eight words on six bits have as many nonzero differences as
    # possible in this lift. The flat comparison has just seven.
    for kind in ("open","seven","dead","flat"):
        cs = flat() if kind == "flat" else raw(kind)
        body = HashBody(6, cs)
        lift = None if kind == "flat" else Lift(cs)
        legal = [x for x in range(64) if not any(violated(c,x) for c in cs)]
        assert len(legal) == {"open":8,"seven":7,"dead":0,"flat":8}[kind]
        diff = Counter(x^y for x in legal for y in legal)
        if lift is not None:
            for d in range(1,64):
                assert bool(lift.recover(d)) == bool(diff[d])
        print(kind, "size", len(legal), "additive quadruples",sum(v*v for v in diff.values()),
              "printed", body.n,len(body.base))
        for seed in (3001,3002):
            rows, sequence = full_chart(6,Random(seed))
            sequence = list(map(int,sequence))
            good = np.array([x in legal for x in sequence])
            for m in (1,2,3,4,5):
                Q = 1 << m
                D = 64//Q
                for mask in (1,55):
                    label = [parity(body.field.tag(x,body.t)&mask) for x in sequence]
                    forced = [len({label[j] for j in range(b,64,Q) if good[j]}) == 1
                              for b in range(Q)]
                    tested = np.array([u and forced[i%Q] for i,u in enumerate(good)])
                    if m == 3 and seed == 3001 and mask == 55:
                        print("signed",raw_trials(body,rows,sequence,Q,good,mask))
                    variants = [1,.91,0]+(["affine"] if kind == "flat" else [])
                    for vis in variants:
                        if vis == "affine":
                            psi,W = affine_reader(Q,D,good)
                        elif vis == 0:
                            psi = normal(rng,(D,Q))
                            psi /= np.linalg.norm(psi)
                            W = normal(rng,(D,3,Q))
                            W /= 1.01*np.linalg.norm(W,axis=(-2,-1),ord=2)[:,None,None]
                        else:
                            psi,W = coherent(Q,D,good,vis,rng)
                        p,joint,lower,actual,raw_hit = check(Q, sequence, good, tested, psi,W,lift,vis==1)
                        charges += W.shape[1]
                        checks += 1
                        if vis == "affine":
                            close(p,sum(forced)/Q)
                        if vis == 1:
                            close(p,sum(forced)/Q)
                            # The clean work after *additional* direct
                            # access can be constant. With only a public
                            # choice among its identical states there is
                            # at most one correct offset out of Q.
                            correct = [i for i in range(Q) if forced[i]]
                            assert actual == 0 or actual+EPS >= lower/2
                            if lift and correct:
                                close(actual, len(correct)*(sum(any(good[b::Q])
                                      for b in range(Q))-1)/(2*Q*Q))
                        if kind == "open" and m in (2,3) and seed == 3001 and mask == 1:
                            print("width",m,"visibility",vis,"rank",W.shape[1],
                                  "p, distinct, lower, decoded, on source",
                                  [round(float(x),9) for x in (p,joint,lower,actual,raw_hit)])
    print("signed contractions",checks,"leading work projections",charges)


if __name__ == "__main__":
    main()
