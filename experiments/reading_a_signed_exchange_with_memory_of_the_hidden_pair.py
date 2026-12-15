"""Receiver charge for an unknown signed pair, with sign-blind advice."""
from itertools import product, combinations, permutations
from swapping_the_two_halves_of_a_quantum_xor_question import entropy, route
from math import sqrt,log2
import numpy as np

from checking_joint_advice_against_a_fresh_pair_of_masks import dag


def pair(d):
    H = np.array([[(-1)**((i&j).bit_count()) for j in range(d)] for i in range(d)])
    assert np.array_equal(H@H,d*np.eye(d))
    B = H-np.diag(np.diag(H))
    G = np.zeros((d,d,d,d))
    i,j = np.where(B!=0)
    G[i,j,j,i] = B[i,j]/(d*(d-1))
    return H,B,G


def best_y(x):
    vals, vecs = np.linalg.eigh(x)
    return (vecs*np.sign(vals))@dag(vecs)


def trace_norm(x):
    return float(np.sum(np.abs(np.linalg.eigvalsh(x))))


def measured(d):
    H,B,G = pair(d)
    D = np.eye(d)
    raw = G.reshape(d*d,d*d)
    transposed = G.transpose(2,1,0,3).reshape(d*d,d*d)
    assert abs(trace_norm(raw)-1)<1.e-12
    ans = trace_norm(B)/(d*(d-1))
    assert abs(ans-trace_norm(transposed))<1.e-12
    readings = []
    for w in (D,H/sqrt(d)):
        score = 0.
        for row in w:
            rest = np.einsum("ijkl,i,k->jl",G,row,row)
            score += np.trace(rest@best_y(rest))
        readings.append(score)
    assert abs(readings[0])<1.e-13 and abs(readings[1]-ans)<1.e-12
    assert 1/(1+sqrt(d))<=ans+1.e-12<=1/sqrt(d-1)+2.e-12
    for shift in range(1,d):
        perm = np.arange(d)^shift
        right = D[perm]
        left = right*B[np.arange(d),perm,None]
        assert np.array_equal(left,left.T) and np.array_equal(left@left,D)
        achieved = np.trace(raw@np.kron(left,right))
        assert abs(achieved-1/(d-1))<1.e-13
    print("dimension",d,"local %.10f dephased %.10f one-way %.10f"%
          (achieved,*readings))


def pauli(d,p):
    x,z = divmod(p,d)
    phase = (1j)**((x&z).bit_count())
    return np.eye(d)[np.arange(d)^x]*phase*np.array(
        [(-1)**((j&z).bit_count()) for j in range(d)])[None,:]


def memory(d,overlap):
    pairs = list(combinations(range(d),2))
    mats = [sqrt(1-overlap)*pauli(d,p)+1j*sqrt(overlap)*np.eye(d)
            for p in range(1,len(pairs)+1)]
    kets = np.asarray(mats)/sqrt(d)
    n = len(kets)
    assert np.max(abs(kets@dag(kets)-np.eye(d)/d))<1.e-13
    assert np.max(abs(dag(kets)@kets-np.eye(d)/d))<1.e-13
    gram = kets.reshape(n,-1)@dag(kets.reshape(n,-1))
    assert np.max(abs(gram-np.eye(n)*(1-overlap)-overlap))<1.e-13
    eig = np.linalg.eigvalsh(gram/n)
    chi = -sum(p*log2(p) for p in eig if p>0)
    assert chi+1.e-12>=(1-overlap)*log2(n)
    return dict(zip(pairs,kets)),chi


def exchange(d,overlap,r):
    """Two directions. Track the full inaccessible purification explicitly."""
    H = pair(d)[0]
    memo,chi = memory(d,overlap)
    order = list(permutations(range(d),2))
    rev = [order.index((j,i)) for i,j in order]
    phases = np.array([H[i,j] for i,j in order])
    # Flags, questions, travel registers, advice, reference.
    psi = np.zeros((2,2)+(d,)*6+(len(order),),complex)
    for m,(i,j) in enumerate(order):
        for bit,prob in enumerate((1-r,r)):
            k = tuple(sorted([i,j]))
            psi[bit,bit,i,j,0,0,:,:,m] = sqrt(prob/len(order))*memo[k]
    psi = route(route(psi,0,2,4),1,3,5)
    def gain(msg,recv):
        # Keeping the sender's flag is essential in the cost calculation.
        return (entropy(psi,recv+(msg,))+entropy(psi,recv+(8,))-
                entropy(psi,recv)-entropy(psi,recv+(8,msg)))/2
    expect = r*log2(d*(d-1))/2
    first = gain(4,(1,3,5,7))
    psi[:,1] *= H[None,None,None,:,:,None,None,None]
    second = gain(5,(0,2,6))
    assert max(abs(first-expect),abs(second-expect))<1.e-10
    psi = route(route(psi,0,2,5),1,3,4)
    true = psi[:,:,:,:,0,0]
    assert abs(np.vdot(true,true).real-1)<1.e-12
    target = 2*sqrt(r*(1-r))
    for sign in (-1,1):
        sub = (true+sign*true[...,rev]*phases)/2
        assert abs(np.vdot(sub,sub).real-.5)<1.e-12
        assert abs(2*np.vdot(sub,sub[::-1,::-1]).real-sign*target)<1.e-12
    print("exchange",d,overlap,r,"joint %.8f bias %.10f received %.10f"%(chi,target,first+second))


def bell(d):
    """A local Bell measurement and its transmitted classical result."""
    resource = np.eye(d)/sqrt(d)
    maps = []
    for p in range(d*d):
        u = pauli(d,p)
        bra = u.conj()/sqrt(d)
        K = np.einsum("ab,bc->ca",bra,resource)
        assert np.max(abs(u@K-np.eye(d)/d))<1.e-13
        maps.append(bra.ravel())
    assert np.max(abs(np.asarray(maps)@dag(np.asarray(maps))-np.eye(d*d)))<1.e-13
    print("Bell branches",d,d*d,"exact recovery")


def silent(d):
    # On seeing a difference m, the signed matching sends i to j and vice versa.
    H = pair(d)[0]
    Id = np.eye(d)
    for s in range(1,d):
        x = np.arange(d)^s
        left = Id[x]*H[np.arange(d),x,None]
        right = Id[x]
        for i,j in enumerate(x):
            for sign in (1,-1):
                v = (np.outer(Id[i],Id[j])+sign*H[i,j]*np.outer(Id[j],Id[i]))/sqrt(2)
                assert np.linalg.norm(left@v@right.T-sign*v)<1.e-12
    print("rare reveal checks",d,2*d*(d-1))


def one_site(d):
    # Construct a skew conference matrix, with no presumed target pair.
    W = np.ones((1,1))
    while len(W)<d:
        W = np.block([[W,W],[-W.T,W.T]])
    H = pair(d)[0]
    Id = np.eye(d)
    A = 1j*(W-Id)/sqrt(d-1)
    assert np.max(abs(A-dag(A)))<1.e-14 and np.max(abs(A@A-Id))<1.e-13
    for shift in range(1,d):
        ind = np.arange(d)
        x = ind^shift
        Bob = A*H*Id[x]*sqrt(d-1)
        assert np.max(abs(Bob-dag(Bob)))<1.e-14 and np.max(abs(Bob@Bob-Id))<1.e-13
        score = H[ind,x]*A[ind,x]*Bob[x,ind]
        assert np.max(abs(score-1/sqrt(d-1)))<1.e-13
    print("one exposed difference",d,"bias %.9f"%(1/sqrt(d-1)))


def root(a):
    v,b = np.linalg.eigh(a)
    assert min(v)>-1.e-10
    return (b*np.sqrt(np.maximum(v,0)))@dag(b)


def psd(a):
    assert np.max(abs(a-dag(a)))<1.e-11 and min(np.linalg.eigvalsh(a))>-1.e-10


def soft(d,rng):
    """A convex combination of product observables. Test each block."""
    H = pair(d)[0]
    I = np.eye(2)
    probs = np.array([.55,.25,.13,.07])
    def obs():
        a = rng.normal(size=(2*d,2*d))+1j*rng.normal(size=(2*d,2*d))
        U = best_y(a+dag(a))
        return U.reshape(d,2,d,2).transpose(0,2,1,3)
    families = [(obs(),obs()) for _ in probs]
    unseen = np.zeros((d,d,2,2),complex)
    block = np.zeros((d,d,4,4),complex)
    left = np.zeros_like(unseen)
    for i,j in product(range(d),repeat=2):
        for p,(A,B) in zip(probs,families):
            unseen[i,j] += p*A[i,j]@dag(A[i,j])
            block[i,j] += p*np.kron(A[i,j],B[j,i])
        R = block[i,j]
        psd(np.kron(unseen[i,j],I)-R@dag(R))
        if i!=j:
            # Memory depends on the pair and is the same for both signs.
            ev,mat = np.linalg.eigh(H[i,j]*(R+dag(R))/2)
            ket = mat[:,-1].reshape(2,2)
            left[i,j] = ket@dag(ket)
    assert np.max(abs(unseen.sum(axis=1)-I))<1.e-12
    assert np.max(abs(left-left.transpose(1,0,2,3)))<1.e-11
    assert max(np.linalg.norm(x@y-y@x)
               for x,y in product(left.reshape(-1,2,2),repeat=2))>.01
    reference = left.sum(axis=1)/(d-1)
    peak = 0.
    for lam in (.02,.3,1.,10.):
        actual = relaxed = comparison = 0.
        for i,j in permutations(range(d),2):
            X,R = unseen[i,j],block[i,j]
            F2 = np.linalg.solve(lam*I+X,X)
            F = root(F2)
            S = root(R@dag(R))
            psd(np.kron((1+lam)*F2,I)-R@dag(R))
            psd(np.kron(sqrt(1+lam)*F,I)-S)
            peak = max(peak,np.linalg.norm(S@np.kron(X,I)-np.kron(X,I)@S))
            actual += max(np.linalg.eigvalsh(H[i,j]*(R+dag(R))/2))
            relaxed += np.trace(left[i,j]@F).real
            comparison += np.trace(reference[i]@F2).real
        assert actual<sqrt(1+lam)*relaxed and lam*comparison<d
    assert peak>1.e-4
    return peak


def stress():
    # Clipping H at one would not give an operator majorant of G.
    G = np.array([[.16,.26],[.26,.75]])
    H = np.diag([.25,2.])
    I = np.eye(2)
    psd(G)
    psd(I-G)
    psd(H-G)
    assert min(np.linalg.eigvalsh(np.diag([.25,1.])-G))<-.08
    for lam in (1.e-4,.01,1.,10.,100.):
        psd((1+lam)*np.linalg.solve(lam*I+H,H)-G)
    rng = np.random.default_rng(1629)
    values = [soft(d,rng) for d in (4,8) for _ in range(10)]
    print("20 local tests, four scales, max commutator %.10f"%max(values))
    # log2 d=256, beta=1/16, L=48 ln 2, gamma=beta/2.
    assert (2**192)/(2**256-1)<2.**-63
    assert 1/(32*sqrt(2))-2**-31>1/64
    assert (63-8)/64>256/512
    print("reference width 256, lower %.10f"%(48/(19*16*16*16)))


if __name__ == "__main__":
    for d in (2,4,8,16):
        measured(d)
        silent(d)
        one_site(d)
        if d<=8:
            bell(d)
    stress()
    for d,r,u in product((2,4),(0.,.0001,.125,.5),(0.,.0625)):
        exchange(d,u,r)
