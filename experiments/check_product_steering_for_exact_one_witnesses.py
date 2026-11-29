"""Dense complex steering checks, exact signed supports and a rare-phase product counterexample."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp,log,prod
from random import Random

import numpy as np

from check_cube_cap_reduction_for_signed_cubic_sat import all_words
from check_curvature_forests_for_refined_exact_one_loss import numbered_loss
from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms
from curvature_forests_for_refined_exact_one_loss import PlanePhase
from parsimonious_tubes_for_planar_cubic_sat import ClauseTubes,loss
from product_steering_for_exact_one_witnesses import (
    diagonal_fit, joined_critical_interval, joined_mass_interval, joined_prices,
    one_site_density, steering_probability, tensor,
)


def random_state(rng,dim):
    a = rng.normal(size=(dim,dim))+1j*rng.normal(size=(dim,dim))
    mat = a@a.conj().T+np.eye(dim)/2
    return mat/np.trace(mat)


def power(mat,exponent):
    e,u = np.linalg.eigh(mat)
    return (u*(e**exponent))@u.conj().T


def sparse_vector(words,amp):
    n = len(words[0])
    state = np.zeros(2**n,complex)
    for word,a in zip(words,amp):
        idx = sum(int(b)<<(n-i-1) for i,b in enumerate(word))
        state[idx] = a
    return state


def cube_supports():
    rng = np.random.default_rng(273)
    counts = Counter()
    for n in (2,3,4):
        cube = list(product(range(2),repeat=n))
        subsets = range(1,1<<len(cube)) if n<4 else rng.integers(1,1<<len(cube),size=96)
        for subset in subsets:
            words = [v for i,v in enumerate(cube) if int(subset)>>i&1]
            active = [i for i in range(n) if len({w[i] for w in words})>1]
            if not active:
                continue
            words = [tuple(w[j] for j in active) for w in words]
            sites = len(active)
            adjacent = any(sum(i!=j for i,j in zip(v,w))==1 for v in words for w in words)
            p = rng.uniform(.3,1.4,len(words))
            p /= p.sum()
            q,lo,hi = diagonal_fit(words,p)
            assert 0 <= hi-lo+2e-12 <= 2e-9
            amp = np.sqrt(p)
            if not adjacent:
                amp = amp*np.exp(1j*rng.uniform(-3,3,len(p)))
            psi = sparse_vector(words,amp)
            factors = [np.diag((1-a,a)) for a in q]
            prob = steering_probability(psi,factors)
            assert abs(log(prob)+hi)<1e-9
            v = tensor([power(a,-.5) for a in factors])@psi
            v /= np.linalg.norm(v)
            marg = [one_site_density(v,[2]*sites,i) for i in range(sites)]
            for a,red in zip(q,marg):
                assert abs(red[1,1]-a)<1.5e-5
            if adjacent:
                i = max(range(sites),key=lambda j:abs(marg[j][0,1]))
                # Positive amplitudes from a one-coordinate neighbor give a strict descent.
                assert abs(marg[i][0,1])>1e-8
                h = marg[i]-np.diag(np.diag(marg[i]))
                trial = list(factors)
                root = power(factors[i],.5)
                trial[i] = root@(np.eye(2)+.025*h)@root
                assert steering_probability(psi,trial)>prob+1e-13
                counts['strict non-diagonal improvements'] += 1
            else:
                assert all(abs(red[0,1])<1e-12 for red in marg)
                for _ in range(4):
                    trial=[random_state(rng,2) for _ in range(sites)]
                    assert steering_probability(psi,trial)<=prob+1e-10
                    counts['noncommuting product comparisons'] += 1
            counts['classified full named supports'] += 1
    # These have exactly the same support and moduli; the signs change the true product optimum.
    plus = np.ones(4)/2
    bell = np.array([1,1,1,-1])/2
    assert np.allclose(one_site_density(bell,[2,2],0),np.eye(2)/2)
    assert steering_probability(bell,[np.eye(2)/2]*2)==.25
    tilted = np.array([[.5,.49],[.49,.5]])
    assert steering_probability(plus,[tilted]*2)>.97
    # The three-word literal relation x+y<=1 has an exact off-diagonal control.
    words = ((0,0),(0,1),(1,0))
    phi = sparse_vector(words,np.ones(3)/np.sqrt(3))
    candidate = np.array([[2/3,1/8],[1/8,1/3]])
    assert abs(steering_probability(phi,[candidate]*2)-14161/46464)<1e-12
    q,_,hi = diagonal_fit(words,[1/3]*3)
    assert np.allclose(q,(3-5**.5)/2) and exp(-hi)<.28
    return counts


def purifications():
    rng=np.random.default_rng(892)
    counts=Counter()
    for dim,k in ((2,2),(2,3),(2,4),(3,2),(3,3)):
        for _ in range(12):
            raw = rng.uniform(.2,1.5,dim)
            raw /= raw.sum()
            entries = raw**(1/(k+1))
            local = np.diag(entries/entries.sum())
            phases = np.exp(1j*rng.uniform(-3,3,dim))*np.sqrt(raw)
            psi = np.zeros(dim**k,complex)
            for j in range(dim):
                psi[j*sum(dim**i for i in range(k))]=phases[j]
            bases=[np.linalg.qr(rng.normal(size=(dim,dim))+1j*rng.normal(size=(dim,dim)))[0]
                   for _ in range(k)]
            psi = tensor(bases)@psi
            factors=[u@local@u.conj().T for u in bases]
            mass = steering_probability(psi,factors)
            assert abs(mass-entries.sum()**(-k-1))<1e-12
            root = tensor([power(r,.5) for r in factors])
            v = np.linalg.solve(root,psi)
            effect = (mass*np.outer(v,v.conj())).T
            ev = np.linalg.eigvalsh(effect)
            assert ev.min()>-2e-13 and abs(ev.max()-1)<1e-12
            accepted = root@effect.T@root.conj().T
            assert np.allclose(accepted,mass*np.outer(psi,psi.conj()),atol=2e-13)
            v /= np.linalg.norm(v)
            for j,r in enumerate(factors):
                assert np.allclose(one_site_density(v,[dim]*k,j),r,atol=2e-13)
            for _ in range(4):
                assert steering_probability(psi,[random_state(rng,dim) for _ in factors])<=mass+1e-12
            counts['purified effect matrix entries']+=accepted.size
            counts['rotated optimal local marginals']+=k
    return counts


def integer_floor(value):
    a,b=value.numerator,value.denominator
    delta=b.bit_length()-a.bit_length()
    if delta>=0:
        return delta-int((a<<delta)>b)
    return delta-int(a>(b<<(-delta)))


def joined():
    counts = Counter()
    for r in (1,2,3,5):
        rows = tuple(tuple(v+1 for v in row) for row in joined_prisms(r))
        words = all_words(rows)
        assert len(words)==2**r+1
        for length in (0,1,3):
            enc = ClauseTubes(rows,length)
            k = 1+3*length
            lifted = [enc.extend(w) for w in words]
            assert all(loss(enc.rows,w)==0 for w in lifted)
            q,dlo,dhi = diagonal_fit(lifted,[1/len(words)]*len(words))
            lo,hi = joined_critical_interval(r,k,31)
            expected = (float(lo)+float(hi))/2
            assert np.max(np.minimum(abs(q-expected),abs(q-(1-expected)/2)))<2e-6
            lower,upper = joined_mass_interval(r,k,31)
            assert -log(float(upper))<=dhi+1e-11 and dlo<=-log(float(lower))+1e-11
            baseline = F(16,729)**(r*k)
            assert joined_prices(r,k,F(1,3))==(baseline,len(words)*baseline)
            counts['full encoded amplitude positions'] += len(lifted)*len(enc.rows)
            counts['signed cost and field enclosures'] += 1
            if r==2 and length==1:
                plane=PlanePhase([tuple(v-1 for v in row) for row in enc.rows],simple_dual=False)
                for bits in (lifted[0], lifted[-1]):
                    counts['complete numbered native clauses']+=numbered_loss(plane,bits)
                    counts['complete printer and anchor words']+=4
    floors=[]
    for r in (1,2,17,64):
        qlo,qhi = joined_mass_interval(r,1,32)
        naive,_ = joined_prices(r,1,F(1,2**r+1))
        assert integer_floor(qlo)==integer_floor(qhi)
        floors.append((r,integer_floor(qlo),integer_floor(naive)))
    assert floors == [(1,5,5),(2,10,12),(17,89,628),(64,333,8383)]
    return counts,floors


if __name__=='__main__':
    for check in (cube_supports,purifications,joined):
        print(check.__name__,check(),flush=True)
