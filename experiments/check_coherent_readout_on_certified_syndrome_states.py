"""Partial traces, genuinely addressed memory interactions and a linear-read endpoint."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import sqrt

import numpy as np

from tensor_syndrome_words_with_full_schur_cube import map_axis


def phases(columns, prime, banned):
    r, m = len(columns[0]),len(columns)
    forms = np.array(list(product(range(prime),repeat=r)))
    checks = np.array(columns).T
    allowed = [[v for v in range(prime) if v != b] for b in banned]
    letters = np.array(list(product(*allowed)))
    syndromes = letters @ checks.T % prime
    weights = np.count_nonzero(forms @ checks % prime,axis=1)
    roots = np.exp(2j*np.pi*np.arange(prime)/prime)
    vectors = roots[(forms @ syndromes.T) % prime] / sqrt(len(letters))
    return forms, allowed, letters, syndromes, weights, vectors


def marginal(state, sites, m, omega):
    rest = [i for i in range(m) if i not in sites]
    packed = state.reshape((omega,)*m).transpose(tuple(sites)+tuple(rest)).reshape(omega**len(sites),-1)
    return packed @ packed.conj().T


def local_controls():
    counts = Counter()
    fixtures = [(3,[(1,)]*6), (3,[(1,0),(0,1),(1,1),(1,0),(0,1),(1,2)]),
                (5,[(1,0),(0,1),(1,2),(2,0)])]
    for q,cols in fixtures:
        m,r,omega = len(cols),len(cols[0]),q-1
        for banned in [(0,)*m,tuple(i%q for i in range(m))]:
            forms, allowed, _, synd, weights, vectors = phases(cols,q,banned)
            H = sum(F(1,omega**int(w)) for w in weights[1:])
            for size in range(1,min(m,3)+1):
                for sites in combinations(range(m),size):
                    complement = [i for i in range(m) if i not in sites]
                    local_words = np.array(list(product(*(allowed[i] for i in sites))))
                    local_s = local_words @ np.array([cols[i] for i in sites]) % q
                    equal = np.all(local_s[:,None,:] == local_s[None,:,:],axis=2)
                    comparator = sum(marginal(v,sites,m,omega) for v in vectors)/len(forms)
                    assert np.allclose(comparator,equal/omega**size)
                    remaining = np.array(list(product(*(allowed[i] for i in complement))))
                    tail_s = remaining @ np.array([cols[i] for i in complement]) % q
                    table = Counter(map(tuple,tail_s))
                    wtail = np.count_nonzero(forms @ np.array([cols[i] for i in complement]).T % q,axis=1)
                    erased = sum(F(1,omega**int(w)) for w in wtail[1:])
                    for b in forms:
                        hit = np.all(synd==b,axis=1)
                        if not np.any(hit):
                            continue
                        pure = hit / sqrt(sum(hit))
                        reduced = marginal(pure,sites,m,omega)
                        coeff = np.array([table[tuple((b-s)%q)]/sum(hit) for s in local_s])
                        assert np.allclose(reduced,coeff[:,None]*equal)
                        dist = sum(abs(np.linalg.eigvalsh(reduced-comparator)))/2
                        assert np.isclose(dist,np.sum(abs(np.diag(reduced-comparator)))/2)
                        lam = sum(hit)*q**r/omega**m
                        for sign in (-1,1):
                            diff = sign*(lam*reduced-comparator)+float(erased)*comparator
                            assert np.min(np.linalg.eigvalsh(diff)) >= -1e-8
                        assert abs(lam-1) <= float(H)+1e-10
                        counts["marginals"] += 1
                        counts["entries"] += reduced.size
                        counts["coherent_entries"] += int(np.count_nonzero(np.triu(abs(reduced)>1e-9,k=1)))
    # Two-site interference survives. The diagonal product gives 1/4 for the same projector.
    _,_,_,s,_,vectors = phases([(1,)]*8,3,[0]*8)
    hit = s[:,0] == 0
    rho = marginal(hit/sqrt(sum(hit)),(0,1),8,2)
    ref = sum(marginal(v,(0,1),8,2) for v in vectors)/3
    bell = np.array([0,1,1,0])/sqrt(2)
    assert np.isclose(rho[1,2],float(F(11,43)))
    assert np.isclose(bell @ rho @ bell,float(F(22,43)))
    assert np.isclose(bell @ ref @ bell,0.5)
    return counts


def unitary(rng, dim):
    raw = rng.normal(size=(dim,dim))+1j*rng.normal(size=(dim,dim))
    return np.linalg.qr(raw)[0]


def circuit(state, work, layers, outcome):
    m = len(work)//2
    memory = np.arange(len(state))
    amplitudes = state[:,None] * work[None,:]
    for mixer, gates in layers:
        amplitudes = (amplitudes @ mixer.T).reshape(len(state),m,2)
        for j,gate in enumerate(gates):
            bit = 1 << (m-j-1)
            low = memory[(memory & bit)==0]
            high = low | bit
            block = np.concatenate((amplitudes[low,j],amplitudes[high,j]),axis=1) @ gate.T
            amplitudes[low,j], amplitudes[high,j] = block[:,:2],block[:,2:]
        amplitudes = amplitudes.reshape(len(state),-1)
    return amplitudes @ outcome.conj()


def addressed_controls():
    rng = np.random.default_rng(709315)
    norms = pairs = actual = nonvacuous = 0
    for cols in ([(1,)]*8,[(1,0)]*4+[(0,1)]*4,[(1,0),(0,1),(1,1)]*2):
        m,r = len(cols),len(cols[0])
        banned = [(2+i)%3 for i in range(m)]
        forms,allowed,_,synd,_,vectors = phases(cols,3,banned)
        checks = np.array(cols).T
        weights = np.count_nonzero((forms[:,None,:]-forms[None,:,:]) @ checks % 3,axis=2)
        for T in range(4):
            layers = [(unitary(rng,2*m),[unitary(rng,4) for _ in cols]) for _ in range(T)]
            work0 = unitary(rng,2*m)[:,0]
            effect = unitary(rng,2*m)[:,0]
            outputs = np.array([circuit(v,work0,layers,effect) for v in vectors])
            ps = np.sum(abs(outputs)**2,axis=1)
            for u,z in enumerate(forms):
                amplitudes = outputs[u].reshape((2,)*m)
                for i, c in enumerate(z @ checks % 3):
                    a,b = np.exp(2j*np.pi*c*np.array(allowed[i])/3)/sqrt(2)
                    rotate = np.array([[a.conjugate(),b.conjugate()],[-b,a]])
                    amplitudes = map_axis(amplitudes,i,lambda matrix: rotate @ matrix)
                tail = [x for j,x in enumerate(amplitudes.flat) if j.bit_count()>T]
                assert np.linalg.norm(tail)<1e-10
                norms += 1
            inner = abs(outputs.conj() @ outputs.T)
            bounds = np.minimum(1., (35/3)**T * (3/5)**weights)
            assert np.all(inner <= bounds*np.sqrt(ps[:,None]*ps[None,:])+1e-10)
            pairs += len(forms)**2
            eps = sum(bounds[0,1:])
            for target in forms:
                hit = np.all(synd==target,axis=1)
                if not any(hit):
                    continue
                prob = np.linalg.norm(circuit(hit/sqrt(sum(hit)),work0,layers,effect))**2
                lam = sum(hit)*3**r/len(hit)
                assert abs(lam*prob-np.mean(ps)) <= eps*np.mean(ps)+1e-9
                # A filtered output of arbitrarily small probability has the same relative bound.
                rare = np.linalg.norm(circuit(hit/sqrt(sum(hit)),work0,layers,effect/64))**2
                assert np.isclose(rare*4096,prob)
                nonvacuous += eps < 1
                actual += 1
    assert nonvacuous
    return norms,pairs,actual,nonvacuous


def exact_constants():
    cases = 0
    for a,k in ((F(1,2),F(3,5)),(F(1,4),F(2,5)),(F(1,6),F(1,3))):
        theta = k*(k-a)/(1-a*k)
        assert k-theta/k == a*(1-theta)
        v = np.array([float(a),sqrt(1-a*a)])
        left = np.diag([1,sqrt(theta)])
        right = sqrt(theta)*np.eye(2)+(1-sqrt(theta))*np.outer(v,v)
        assert np.isclose(np.linalg.svd(left@right,compute_uv=False)[0],float(k))
        cases += 1
    assert 5**15 > 2**11*3**15 and 35**3 < 3**10
    for r in (4,5,8,12,16,24,32,48,64,96):
        L = 6*r
        H = (1+F(2,2**L))**r-1
        E = (1+F(6,2**L))**r-1
        assert 2*3**r*E < F(1,2**r)
        pass_prob = (1+2*F(-1,2)**L)/3
        assert F(1,3)<pass_prob<F(17,50)
        assert 1-H>0
    return cases,10


if __name__ == "__main__":
    print("Coherent reduced states and matrix entries:",dict(local_controls()),flush=True)
    print("Excitation supports, postselected overlaps, physical readouts, strict ceilings:",
          addressed_controls(),flush=True)
    print("Exact single-site filters and linear detection endpoints:",exact_constants())
