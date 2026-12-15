"""Charge the two deliveries from a single sign-labelled purification.

Keep the two flags, the two home registers, the two travel registers, the two
memory registers and the inaccessible reference. Neither party has a sign copy.
"""
from itertools import combinations
from math import log2, sqrt

import numpy as np
from a_signed_exchange_with_the_same_reduced_input import I, X, Y, Z, adj, bell, field


def S(mat):
    p = np.linalg.eigvalsh(mat)
    assert p.min() > -1e-11 and np.isclose(p.sum(), 1.)
    p = p[p > 1e-13]
    return -p @ np.log2(p)


def entropy(psi, sites):
    rest = tuple(i for i in range(psi.ndim) if i not in sites)
    size = int(np.prod([psi.shape[i] for i in sites]))
    y = psi.transpose(sites+rest).reshape(size, -1)
    # Restrict to the nonzero coordinate rows before taking the Gram matrix.
    y = y[np.any(y, axis=1)]
    if y.shape[0]>y.shape[1]:
        y = adj(y)
        y = y[np.any(y, axis=1)]
    return S(y@adj(y))


def cmi(psi, msg, bob):
    return (entropy(psi, bob+(msg,)) - entropy(psi, bob)
            +entropy(psi, bob+(8,)) - entropy(psi, bob+(8,msg)))


def state(i, j, delta, mode):
    # A Bell pair masks the phase, plus a possibly mixed and asymmetric qubit.
    # The tag in the second mode also depends on which vertices are present.
    t = (i^j)-1
    v = bell(t,field(4)[i,j])
    axis = np.cos(t*2*np.pi/3)*X+np.sin(t*2*np.pi/3)*Z
    if mode and 0 in (i,j):
        axis = Y
    e, w = np.linalg.eigh((I+delta*axis)/2)
    tag = w*np.sqrt(np.maximum(e,0))
    return np.kron(v.reshape(2,2,1), tag.reshape(1,2,2))


def info(mats):
    cond = [sum(mats[i,j] for j in range(4) if i!=j)/3 for i in range(4)]
    level = sum(map(S,cond))/4
    return S(sum(cond)/4)-level, level-sum(map(S,mats.values()))/12


def check(delta, mode, reverse, r):
    # Alice and Bob below are roles. The extra input always sits at the
    # original second site. It follows that site under reversal.
    a,b = ((4,2) if reverse else (2,4))
    src = np.zeros((4,4,a,b,24),complex)
    label = np.zeros(24)
    H = field(4)
    left,right = {},{}
    for k,(i,j) in enumerate(combinations(range(4),2)):
        w = state(i,j,delta,mode)
        if reverse:
            w = w.transpose(1,0,2)
        left[i,j] = left[j,i] = np.einsum('ijk,ljk->il',w,w.conj())
        right[i,j] = right[j,i] = np.einsum('ijk,ilk->jl',w,w.conj())
        for bit,s in enumerate((-1,1)):
            ref = slice(4*k+2*bit,4*k+2*bit+2)
            label[ref] = s
            src[i,j,:,:,ref] = w/sqrt(24)
            src[j,i,:,:,ref] = s*H[i,j]*w/sqrt(24)
    assert np.isclose(np.linalg.norm(src),1)
    # Both original questions sit at home on the idle flag, and both are
    # already on the outbound registers when the flag pair equals 11.
    psi = np.zeros((2,2,4,4,4,4,a,b,24),complex)
    psi[0,0,:,:,0,0] = sqrt(1-r)*src
    psi[1,1,0,0] = sqrt(r)*src
    one = cmi(psi,4,(1,3,5,7))
    psi[1,1,0,0] *= H[:,:,None,None,None]
    two = cmi(psi,5,(0,2,6))
    # Return the delivered questions to opposite home registers at flag 11.
    final = np.zeros((2,2,4,4,a,b,24),complex)
    final[0,0] = psi[0,0,:,:,0,0]
    final[1,1] = psi[1,1,0,0].swapaxes(0,1)
    score = np.vdot(final*label, final[::-1,::-1]).real
    assert abs(score-2*sqrt(r*(1-r))) < 1.e-11
    key_a,chi_a = info(left)
    key_b,chi_b = info(right)
    charge = r*(log2(12)-key_a-chi_b)
    assert abs(one-charge)+abs(two-charge)<1.e-10
    if not mode:
        assert abs(key_a)+abs(key_b)<1e-11
        assert abs(chi_a+chi_b-1+S((I+delta*Z)/2))<1.e-11
    print('reverse',reverse,'tag',mode,delta,'weight',r,
          'key %.8f %.8f chi %.8f %.8f both %.9f bias %.9f' %
          (key_a,key_b,chi_a,chi_b,charge,score))
    return (one+two)/2


if __name__=='__main__':
    for mode,delta,r in ((0,0.,.125),(0,.125,.125),(0,.75,.125),(1,.75,.125),(1,1.,.5)):
        a,b = (check(delta,mode,k,r) for k in (False,True))
        if delta:
            assert a<b-1.e-6
