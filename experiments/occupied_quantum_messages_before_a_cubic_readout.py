"""True wire spectra, conditional insertions and the signed three-path control."""

from collections import defaultdict
from math import sqrt

import numpy as np

from cubic_cut_release_and_schmidt_tail_equality import cubic, discarded, example

TOL = 5e-11


def marginal(state,dim):
    # Store every other local basis index while tracing out the message.
    table = defaultdict(list)
    for (memory,wire,word,work),amp in state.items():
        table[memory,word,work].append((wire,amp))
    rho = np.zeros((dim,dim))
    for entries in table.values():
        for j,x in entries:
            for k,y in entries:
                rho[j,k] += x*y
    return rho


def circuit(b,project=(),inspect=False):
    """Order is dummy-or-error site, x sites, cube sites, blank end.
    A is 1..n, B is n+1..2n, and zero is idle.
    """
    n = 1 << b
    labels = sorted(cubic(b),key=lambda y:y % n)
    # Left starter has a perfectly orthogonal copy of the actual outgoing wire.
    state = {(0,0,0,-1):1/sqrt(3)}
    for x in range(n):
        state[1+x,1+x,0,-1] = 1/sqrt(3*n)
        state[1+n+x,1+n+x,0,-1] = -1/sqrt(3*n)

    def send(s,direction,j):
        if inspect:
            rho = marginal(s,2*n+1)
            want = np.diag([1/3]+[1/(3*n)]*(2*n))
            assert np.max(abs(rho-want)) < TOL
            assert np.linalg.eigvalsh(rho)[-1] > np.linalg.eigvalsh(rho)[-2]
        if (direction,j) in project:
            return {z:a for z,a in s.items() if z[1]==0}
        return s

    def write(s,bit,forward):
        t = {}
        for (memory,wire,word,work),amp in s.items():
            use = wire>0 and (forward or wire <= n)
            if use:
                word ^= labels[(wire-1)%n] & (1 << bit)
            t[memory,wire,word,work] = amp
        assert len(s)==len(t)
        return t

    for j in range(2*b+1):
        state = send(state,1,j)
        if j<2*b:
            state = write(state,j,True)
    # Right local isometry: the three alternative images occupy disjoint slots.
    back = {}
    for (memory,wire,word,work),amp in state.items():
        assert work == -1
        if not wire:
            for x in range(n):
                back[memory,x+1,word,x] = amp/sqrt(n)
        elif wire<=n:
            back[memory,0,word,wire-1] = amp
        else:
            back[memory,wire,word,wire-n-1] = amp
    for j in reversed(range(2*b+1)):
        back = send(back,-1,j)
        if j:
            back = write(back,j-1,False)
    # Left relabelling is an injection into (private x, path).
    paths = np.zeros((3,n))
    for (memory,wire,word,x),amp in back.items():
        assert word==labels[x]
        pairs = ((x+1,0),(0,x+1),(n+x+1,n+x+1))
        k = pairs.index((memory,wire))
        assert not paths[k,x]
        paths[k,x] = amp
    # Complete orthogonal readout. The top row signals the good path.
    read = np.array([[1,1,1],[1,-1,0],[1,1,-2]])/np.sqrt([[3],[2],[6]])
    assert np.linalg.norm(read@read.T-np.eye(3)) < TOL
    # The extra site changes exactly one output-coordinate bit upon failure.
    for k in range(3):
        for x,y in enumerate(labels):
            assert ((y ^ ((k>0) << b)) in labels) == (k==0)
    return read @ paths, (read**2) @ (paths**2)


def two_sweeps(b):
    n = 1 << b
    out,dephased = circuit(b,inspect=True)
    assert abs(np.linalg.norm(out)-1) < TOL
    assert np.allclose(out[0],1/(3*sqrt(n)),rtol=0,atol=TOL)
    assert np.allclose(dephased[0],1/(3*n),rtol=0,atol=TOL)
    for j in range(2*b+1):
        for d in (1,-1):
            solo,incoherent = circuit(b,[(d,j)])
            assert np.linalg.norm(out[0]-solo[0]) < TOL
            assert abs(incoherent[0].sum()-1/9) < TOL
            assert abs((out[0]**2).sum()-1/9) < TOL
        both,_ = circuit(b,[(1,j),(-1,j)])
        assert not np.any(both)
    print("sweeps b, sends, actual, dephased, single, both",b,4*b+2,
          *(round(float(v),9) for v in ((out[0]**2).sum(),dephased[0].sum(),
                                       (solo[0]**2).sum(),(both[0]**2).sum())))


def sq(y):
    return np.linalg.norm(y.ravel())**2


def eig(y):
    # Leading projector on the two-dimensional wire, basis order (wire,left,right).
    u,_,_ = np.linalg.svd(y.reshape(2,-1),full_matrices=False)
    return np.outer(u[:,0],u[:,0].conj())


def proj(P,y):
    return (P@y.reshape(2,-1)).reshape(y.shape)


def interactive_trial(seed):
    # Local unitaries on (wire,left) then (wire,right). The latter receiver
    # measures the wire weakly, broadcasts c, and returns the same wire.
    rng = np.random.default_rng(seed)
    d = 8

    def unit(n,scale):
        z = rng.standard_normal((n,n)) + 1j*rng.standard_normal((n,n))
        v,u = np.linalg.eigh((z+z.conj().T)*scale)
        return (u*np.exp(1j*v))@u.conj().T

    left,right = unit(d,.25), unit(d,.19)
    spec = np.array([1,.27,.12,.04,.01,.003,.001,0])
    spec /= np.linalg.norm(spec)
    x,y = [left @ np.diag(spec * (np.arange(d) < cap)) @ right for cap in (d,2)]
    tau = sq(x-y)
    A,B,C = unit(2*d,.016), unit(2*d,.024), unit(2*d,.09)

    def first(z):
        return (A @ np.vstack((z,np.zeros_like(z)))).reshape(2,d,d)

    def second(z,c):
        sent = (B @ z.transpose(0,2,1).reshape(2*d,d)).reshape(2,d,d).transpose(0,2,1)
        prob = np.array([.8,.15])[:,None,None]
        return sent*np.sqrt(prob if c else 1-prob)

    def output(z):
        # The returned wire remains local work at the left.
        return (C @ z.reshape(2*d,d)).reshape(2,d,d)

    true,approx = first(x),first(y)
    P = eig(true)
    cost = tau + sq(true-proj(P,true))
    approx = proj(P,approx)
    assert sq(true-approx) <= cost+TOL
    defect = mass = gap = herald = 0.
    Qs = []
    returned = np.zeros((2,2),dtype=complex)
    for c in (0,1):
        a,draft = second(true,c),second(approx,c)
        Q = eig(a)
        Qs.append(Q)
        cost += sq(a-proj(Q,a))
        end,compressed = output(a),output(proj(Q,draft))
        assert np.linalg.matrix_rank(compressed.reshape(2*d,d),tol=1e-11) <= 2
        defect += sq(end-compressed)
        mass += sq(compressed)
        # The second copy is tested on the altered trajectory too, as a comparator.
        gap += abs(sq(a-proj(Q,a))-sq(draft-proj(Q,draft)))
        prob = np.array([.8,.15])
        D = np.diag(np.sqrt(prob if c else 1-prob))
        returned += D @ Q @ D
        # Private work controls selection without changing the measured word.
        herald += sum(abs(end[c,k%8,k//8])**2 for k in cubic(3))
    # Compress the second projector on the clean classical-record input.
    # Since the first projection preserves this input subspace, a nonzero
    # compressed commutator proves noncommutation in a unitary dilation.
    R = np.kron(P,np.eye(d))
    S = B.conj().T @ np.kron(returned,np.eye(d)) @ B
    noncomm = np.linalg.norm(R@S-S@R)
    assert defect <= cost+TOL and cost<.5 and mass<=1+TOL
    assert min(gap,noncomm,herald,np.linalg.norm(Qs[0]-Qs[1])) > 1e-5
    return defect,cost,mass,herald,noncomm,gap


def late():
    # Sender's private label c controls the sent pure state and is only measured
    # for the terminal public record. The receiver has no advance access to c.
    states = np.zeros((2,2,2))  # c,wire,payload
    states[0,0,0],states[1,1,0] = 1/sqrt(2),1/sqrt(2)
    H = np.array([[1,1],[1,-1]])/sqrt(2)
    gate = H @ np.diag([1,1j]) @ H
    sent = np.kron(np.eye(2),np.kron(gate,np.eye(2)))
    true = sent @ states.ravel()
    late_cost = late_mass = 0.
    for c in (0,1):
        rank_one = np.diag(np.arange(2)==c)
        F = np.kron(rank_one,np.eye(4))
        P = sent @ np.kron(np.eye(2),np.kron(rank_one,np.eye(2))) @ sent.conj().T
        assert np.linalg.norm(F@P-P@F) < TOL
        late_cost += sq(F@(true-P@true))
        late_mass += sq(F@P@true)
    assert abs(late_cost) < TOL and abs(late_mass-1) < TOL
    assert abs(sq(states[:,1,:])-.5)<TOL
    print("late record, causal/commuting rank-one error",.5,round(late_cost,8))


def suffix_stream():
    # Pure input local to site zero: only the unprinted suffix is communicated.
    for b in (3,5,7,31,127,511):
        p,alpha = 1/b**2,.625
        costs = [discarded(b,p,alpha,j,1) for j in range(1,2*b)]
        if b<=7:
            state = example(b,p,alpha)
            for j,cost in enumerate(costs,1):
                # Prefix sites are already emitted; entropy belongs to the bus marginal.
                a = state.reshape(-1,1 << j)
                loss = 1-np.linalg.svd(a,compute_uv=False)[0]**2
                assert abs(loss-cost)<TOL
            assert abs(sum(state[z]**2 for z in cubic(b))-p)<TOL
        print("suffix b, raw qubits, discarded/(bp)",b,b*(2*b-1),
              round(sum(costs)/(b*p),8))


if __name__ == "__main__":
    for b in (3,5,7):
        two_sweeps(b)
    late()
    rows = np.array([interactive_trial(seed) for seed in range(64)])
    for name,v in zip(("worst cost","largest error","smallest mass",
                       "minimum commutator","minimum altered discrepancy"),(
        rows[:,1].max(),rows[:,0].max(),rows[:,2].min(),rows[:,4].min(),
        rows[:,5].min()),strict=True):
        print("64 adaptive exchanges,",name,round(float(v),10))
    suffix_stream()
