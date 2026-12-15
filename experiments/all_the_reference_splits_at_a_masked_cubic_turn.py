"""The 496 optimal Bell splits at one physical protocol boundary, mask 641."""
from itertools import product

import numpy as np

from turning_the_tagged_exchange_with_one_common_boundary import FIRST, field, h, signals, record


def dot(x, y):
    return (int(x) & int(y)).bit_count() % 2


# Fixed action signs after factoring the two local phases.
WALSH = np.array([[1-2*dot(i, j) for j in range(32)] for i in range(32)])


def bases(a, b):
    forms = []
    span = {0}
    for bit in range(1,32):
        if bit not in span and not dot(bit,b):
            forms.append(bit)
            span |= {i ^ bit for i in span}
    forms.append(a)
    assert len(forms) == 5
    xx = [sum(dot(t,x)<<i for i,t in enumerate(forms)) for x in range(32)]
    yy = [0]*32
    for t in range(32):
        val = 0
        for i,f in enumerate(forms):
            if t >> i & 1:
                val ^= f
        yy[val] = t
    assert all(dot(y,b)==yy[y]>>4 for y in range(32))
    assert np.array_equal(WALSH[np.ix_(xx,yy)],WALSH)
    return xx, yy


def bell_labels():
    # Matrix of changes of basis in the exchange orientation. After the
    # controlled local changes, track all sixteen terms, in both orders.
    L = [0,2,3,1]
    phases = np.empty((16,16),int)
    original = {(j,i^j,i,i^L[j]) for i,j in product(range(4),repeat=2)}
    assert len(original)==16
    assert len({(u,v) for _,u,_,v in original})==16
    for x,y in product(range(16),repeat=2):
        alpha, beta = x&3, x>>2
        gamma, delta = y&3, y>>2
        labels = set()
        signs = set()
        for i,j in product(range(4),repeat=2):
            w,z = j^gamma, i^beta
            u,v = i^j, i^L[j]
            t = dot(alpha,i)^dot(delta,L[j])^dot(alpha,w^u)^dot(delta,z^v)
            signs.add(1-2*t)
            e = L.index(beta)
            labels.add((w^e, u^beta^e, z^gamma, v^gamma^L[gamma]))
        assert labels==original and len(signs)==1
        phases[x,y] = signs.pop()
    assert np.array_equal(phases,WALSH[:16,:16])
    return phases


def amplitudes(side):
    cols = []
    for x in range(32):
        v = [1.]
        # After conditioning the proper local work on the retained pad r,
        # the two coherent terms are equivalent by an on-site Z correction.
        for j in range(5):
            v = np.kron(v,signals(FIRST,j,side,x>>j & 1,0))
        cols.append(v)
    return np.array(cols)


def ent_flag(p):
    return h(np.diag(np.sqrt([1-p,p])))


def compare():
    chi = field()
    assert np.unique(1-2*chi,axis=0).shape==(32,64)
    bell = bell_labels()
    # left sends A_x, right sends B_y. Rows are (x, B_y), columns (y, A_x).
    A,B = amplitudes(0),amplitudes(1)
    mat = np.einsum('xa,yb->xbya',A,B)/32
    def cost(signs):
        block = (mat*signs[:,None,:,None]).reshape(32*B.shape[1],-1)
        return h(block)
    d0 = cost(WALSH)-cost(np.ones((32,32)))
    assert abs(d0-record(FIRST)[2])<1.e-12
    seen = []
    for a,b in product(range(1,32), repeat=2):
        if not dot(a,b):
            continue
        x,y = bases(a,b)
        f = bell[np.ix_(np.array(x)%16,np.array(y)%16)]
        rem = f*WALSH
        assert np.unique(f,axis=0).shape[0]==16
        assert np.unique(rem,axis=0).shape[0]==2
        d1 = cost(f)-cost(rem)
        seen.append(((d0+d1)/2,a,b))
    assert len(seen)==496
    lo,hi=min(seen),max(seen)
    assert abs(hi[0]-lo[0]-1.) < 1.e-12
    assert abs(hi[0]-d0)<1.e-12
    # At every coordinate assigned to one perfect copy or no copy,
    # changing the indicated phase only affects a single tensor factor.
    labelled = {(a,b):p for p,a,b in seen}
    assert abs(labelled[(1,1)]-labelled[(4,4)]-1)<1.e-12
    # Evaluate all four phase entropies on a coherent mixture of idle and
    # full forward action. Both parties retain orthogonal control copies.
    for prob in (.125,.5,.9375):
        # The two local copies turn the reduced matrix into a direct sum.
        def entropy(rank):
            amps = np.r_[np.full(rank,np.sqrt((1-prob)/rank)),
                          np.full(32,np.sqrt(prob/32))]
            return h(np.diag(amps))
        d = ((entropy(32)-entropy(1))+(entropy(16)-entropy(2)))/2
        fee = (entropy(1)-ent_flag(prob))/2
        assert abs(d-4*(1-prob))<1.e-11
        assert abs(d+2*fee-4-prob)<1.e-11
    print('Bell controls',len(seen),'ordinary phase %.10f'%d0)
    print('minimum %.10f maximum %.10f exact excess floor %.10f' %
          (lo[0],hi[0],(hi[0]-lo[0])/2))
    print('representative coordinate gaps',
          [round(float(d),10) for d,a,b in seen if a==b and a.bit_count()==1])


if __name__=='__main__':
    compare()
