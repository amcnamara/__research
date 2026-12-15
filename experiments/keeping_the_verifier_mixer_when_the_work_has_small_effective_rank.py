"""Small effective work rank without a supplied support basis.

Exercise the actual fixed-mixer verifier in both signs.  Gram fitting sees
only estimates from controlled preparations on sampled reports.  Explicit
work coordinates and the population are used to audit the fit.
"""
from math import pi, sqrt

import numpy as np

from using_a_fixed_verifier_mixer_after_erasing_the_report_work import (
    File, Mixer, close, columns, grid, phase, TOL
)


def printed(sign, tail, dim=8):
    assert 0<=tail<1 and dim>=4
    item = File(2,sign)
    # Three mutually orthogonal directions, then a dense change of basis.
    q = np.arange(dim)[:,None]
    u = np.exp(2j*pi*q*(1+q.T)/dim)/sqrt(dim)
    close(u.conj().T@u,np.eye(dim))
    a,b,c = u.T[:3]
    scale = sqrt(1-tail)
    source = []
    success = []
    center = []
    adverse = []
    for x in range(4):
        s,t = (-1)**(x&1),(-1)**(x>>1)
        source.append(scale*(sqrt(3)*a+s*b)/2+sqrt(tail)*t*c)
        success.append((a-3*sqrt(3)*s*b)/sqrt(28))
        center.append(s*b)
        adverse.append(t*c)
    ops = [Mixer(np.array(h)) for h in (success,center,adverse)]
    return item,item.target[:,None]*np.array(source)[item.labels],ops


def verify(item,mix,v):
    return mix.check(item,v/sqrt(len(v)))


def draw(item,f,rng,count):
    # Independent uniform word draws. This is not conditional on verification.
    return f[rng.integers(0,len(item.words),count)].T.copy()


def original(item,f,ops,tail):
    for mixer,want in zip(ops,((1-tail)*3/28,(1-tail)/4,tail)):
        close(verify(item,mixer,f),want)
        mixer.check_original(item)
    # Alias condition of both the input and each phase rule.
    mask = item.words[(item.words&2)!=0]
    close(f[mask],f[mask^4])
    return f.T@f.conj()/len(f)


def two_coins(z):
    # Expectation z/4, realized by a uniformly sampled phase rule.
    for factor,b in ((1,z.real),(1j,z.imag)):
        for sign in (-1,1):
            yield factor*(b/2+1j*sign*np.sqrt(1-b**2/4))


def cancellation(item,f,ops,rho):
    m,n,_ = ops
    eig = np.linalg.eigvalsh(rho)
    close(eig[-2:],np.array([.25,.75]))
    close(verify(item,m,f@rho.T),0)
    refl = np.eye(len(rho))[None,:,:]-2*np.einsum("xa,xb->xab",f,f.conj())
    close((refl.mean(axis=0)+np.eye(len(rho)))/2,np.eye(len(rho))-rho)
    stop = 32
    q = np.eye(len(rho))-rho
    average = np.zeros_like(f)
    alt = []
    for g in f:
        z = f@g.conj()
        close(verify(item,m,z[:,None]*g),0)
        close(verify(item,n,phase(z)[:,None]*g),0)
        # One more complement factor at every iteration, contracted over
        # its independent sign and report sample.
        t = f
        for _ in range(stop):
            average += (t@g.conj())[:,None]*g/(len(f)*stop)
            t = t@q.T
    exact = f@(np.eye(len(rho))-np.linalg.matrix_power(q,stop)).T/stop
    close(average,exact)
    achieved = verify(item,m,average)*stop**2
    # Separately exercise a unitary realization, not the mean as a gate.
    rng = np.random.default_rng(41)
    for length in [0,1,4,16,stop-1]:
        g = draw(item,f,rng,1)[:,0]
        t = f
        for _ in range(length):
            if rng.integers(2):
                op = refl[rng.integers(len(refl))]
                close(op@op,np.eye(len(rho)))
                t = t@op.T
        z = t@g.conj()
        samples = list(two_coins(z))
        close(np.mean(samples,axis=0),z/4)
        close(abs(np.array(samples)),1)
        alt.append(np.mean([verify(item,m,y[:,None]*g) for y in samples]))
    print("sign",item.sign,"scaled",achieved,"five seeds",np.round(alt,8))


def gram_fit(samples,rng,shots,rank,threshold):
    # Hadamard statistics on the two quadratures, estimated independently.
    # The classical step sees no sample vectors.
    k = samples.shape[1]
    target = samples.conj().T@samples
    hits = [rng.binomial(shots,np.clip((1+x)/2,0,1)) for x in (target.real,target.imag)]
    observed = (2*hits[0]/shots-1)+1j*(2*hits[1]/shots-1)
    observed = np.triu(observed,1)
    observed = (observed+observed.conj().T+np.eye(k))/k
    spectrum,vec = np.linalg.eigh(observed)
    pick = [j for j in range(k-1,k-1-rank,-1) if spectrum[j]>=threshold]
    return vec[:,pick]/np.sqrt(spectrum[pick]),observed


def phase_tries(item,g,v,mix,shift):
    z = v@g.conj()+shift
    # The assignment is ignored except through the source and its report.
    state = phase(z)[:,None]*g
    close(np.linalg.norm(state,axis=1),1)
    mask = item.words[(item.words&2)!=0]
    close(state[mask],state[mask^4])
    return verify(item,mix,state)

def lcu(blocks,coeff):
    """Recover the actual success flag amplitude and check every inverse."""
    n,d,_ = blocks.shape
    assert n&(n-1)==0
    h = np.array([[(-1)**((i&j).bit_count()) for i in range(n)]
                  for j in range(n)])/sqrt(n)
    start = np.zeros((n,d),dtype=complex)
    start[:,0] = coeff/np.linalg.norm(coeff)
    after = h@np.einsum("iab,ib->ia",blocks,start)
    close(np.einsum("iab,ia->ib",blocks.conj(),h@after),start)
    p = np.linalg.norm(after[0])**2
    return after[0]/sqrt(p),p


def projected(item,f,ops,rho,tail,rank):
    # Diagnostic budget only, smaller than the worst-case uniform guarantee.
    rng = np.random.default_rng(69178+item.sign)
    k,shots = 32,1<<17
    samples = draw(item,f,rng,k)
    weight,noisy = gram_fit(samples,rng,shots,rank,.12)
    assert weight.shape==(k,rank)
    cov = samples@samples.conj().T/k
    exact = samples.conj().T@samples/k
    nu = np.linalg.norm(noisy-exact,2)
    delta = np.linalg.norm(cov-rho)
    embed = samples@weight/sqrt(k)
    l,s,r = np.linalg.svd(embed,full_matrices=False)
    polar = l@r
    proj = polar@polar.conj().T
    close(proj@proj,proj)
    missing = 1-np.trace(proj@rho).real
    assert missing<=tail+2*sqrt(rank)*delta+rank*(.12+2*nu)+TOL
    assert max(abs(s**2-1))<=nu/.12+TOL
    directions = np.vstack([grid(4)*1j**j for j in range(4)])
    blocks = columns(samples.T)
    hits,prep,wrong = [],[],[]
    for h in directions:
        u,p = lcu(blocks,weight@h)
        assert p>=.12-nu-TOL
        prep.append(p)
        close(u,embed@h/np.linalg.norm(embed@h))
        assert np.linalg.norm(u-polar@h)<=2*nu/.12+TOL
        hits.append(phase_tries(item,u,f,ops[0],.001))
        wrong.append(phase_tries(item,u,f,ops[2],.001))
    print("fit",item.sign,"tail",tail,"Gram",round(nu,8),
          "lost",round(missing,8),"seed cost floor",round(min(prep),8),
          "normalized",round(float(np.mean(hits)),8),
          "one seed try",round(float(np.mean(np.array(prep)*hits)),8),
          "tail-only mean",round(float(np.mean(wrong)),10))
    assert np.mean(np.array(prep)*hits)>.01


def omitted(item,f,ops,rho,tail):
    # Drop the wrong direction despite all the original gain depending on it.
    _,v = np.linalg.eigh(rho)
    plane = v[:,-2:]
    close(verify(item,ops[2],f),tail)
    for h in grid(4):
        close(phase_tries(item,plane@h,f,ops[2],.001),0)


def check():
    for sign in (0,1):
        for tail in (0.,1/256):
            item,f,ops = printed(sign,tail)
            rho = original(item,f,ops,tail)
            if tail==0:
                cancellation(item,f,ops,rho)
            else:
                assert tail<(1-tail)*3/28/16
                omitted(item,f,ops,rho,tail)
            projected(item,f,ops,rho,tail,2)


if __name__=="__main__":
    check()
