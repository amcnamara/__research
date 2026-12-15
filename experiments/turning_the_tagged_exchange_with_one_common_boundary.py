"""Test the same decoded boundary on both sides of a direction change.

Retain both word references. Direct pure-state contractions use a compact
basis indexed by locally retained classical values. No entropy of a
purifying or residual register is dropped as a missing environment.
"""
from math import pi, sqrt, cos, sin
import numpy as np
from two_endpoint_recoveries_with_one_shared_masked_bit import cubic, exchange

# (sending side, cross pair, signal half-angle). The left copy of x_5
# carries the two-share encoding of the sixth word bit.
FIRST = [(1, 1, .033), (0, 0, pi/4), (0, 1, pi/4), (0, 4, .23)]
SECOND = [(0, 4, .071), (1, 2, pi/4), (1, 3, pi/4), (1, 4, pi/4)]


def field():
    values = np.array([cubic(i) for i in range(4096)]).reshape(64, 64).T
    cross = values ^ values[:1] ^ values[:, :1] ^ values[0, 0]
    right = cross[2**np.arange(1, 6)].T @ (2**np.arange(5))
    assert np.array_equal(np.bincount(right), np.full(32, 2))
    assert all(cross[i, j] == ((i//2) & int(right[j])).bit_count() % 2
               for i in range(64) for j in range(64))
    return cross


def ent(s):
    p = s[s > 1.e-13]
    assert abs(sum(p)-1.) < 3.e-12
    return -p@np.log2(p)


def h(t):
    return ent(np.linalg.svd(t, compute_uv=False)**2)


def signals(history, j, side, x, r):
    v = np.array([1.])
    for a, b, theta in history:
        if (a, b) == (side, j):
            state = [cos(theta), (-1)**(x ^ r)*sin(theta)]
            v = np.kron(v, state)
    return v


def pair(history, j, swap, phase):
    # Pure Choi tensor axes A, B, R_left, R_right. Keep both endpoints
    # of a masked bit at j = 4, including a copy r at the sender.
    pads = 2 if j == 4 else 1
    al = signals(history, j, 1, 0, 0).size
    bl = signals(history, j, 0, 0, 0).size
    t = np.zeros((2*pads, al, 2*pads, bl, 2, 2), complex)
    for r in range(pads):
        for x in range(2):
            for y in range(2):
                a = signals(history, j, 1, y, r)
                b = signals(history, j, 0, x, r)
                # The left local basis has the promised extra copy r,
                # so the index x,(r xor x) identifies every record.
                left = 2*(r ^ x)+x if pads == 2 else x
                right = 2*r+y
                t[left, :, right, :, x, y] = ((-1)**(phase*x*y)
                    * np.outer(a, b)/(2*sqrt(pads)))
    t = t.reshape(2*pads*al, 2*pads*bl, 2, 2)
    if swap:
        t = t.swapaxes(2, 3)
    # Complementary Schmidt decompositions of the SAME purified state.
    m, n = t.shape[:2]
    ab = h(t.reshape(m, -1))
    ba = h(t.transpose(1, 0, 2, 3).reshape(n, -1))
    left = h(t.transpose(0, 2, 1, 3).reshape(2*m, -1))
    right = h(t.transpose(1, 3, 0, 2).reshape(2*n, -1))
    assert abs(left-right)<3.e-12
    return np.array([ab, ba, left, right])


def record(history, split=None):
    decomp = [pair(history, j, j==split, phase) for j in range(5) for phase in (0, 1)]
    a, b = np.array(decomp).reshape(5, 2, 4).sum(axis=0)
    assert np.allclose(a[:2], b[:2])
    return np.array([a[0], a[1], *(b[2:]-a[2:])])


def turn():
    field()
    seq = FIRST+SECOND
    trace = np.array([record(seq[:i]) for i in range(len(seq)+1)])
    assert abs(trace[0,2]-5) < 1.e-12 and abs(trace[-1,2]) < 1.e-12
    assert np.max(abs(trace[:,2]-trace[:,3])) < 1.e-12
    split = record(FIRST, 4)
    assert abs(split[2]-trace[len(FIRST),2]) > .1
    for l,u,b in ((0,len(FIRST),1),(len(FIRST),len(seq),0)):
        charges = []
        for i in range(l,u):
            a = seq[i][0]
            d = trace[i+1]-trace[i]
            charges.append((d[1-a]-d[a])/2)
        v = sum(x for x, (a,_,_) in zip(charges,seq[l:u]) if a==b)
        c = sum(charges)
        assert min(charges)>=-1.e-12 and v>0
        delta = trace[u]-trace[l]
        assert abs(delta[b]-delta[1-b]-2*(c-2*v))<1.e-11
        assert -delta[2+b] <= 2*c + 132*sqrt(v)
        guess = np.prod([cos(t) for a,_,t in seq[l:u] if a==b])
        assert guess >= 2**(-v)
        print("receiver", b, "signed T, total fee, opposite, overlap",
              *("%.10f" % x for x in [delta[b]-delta[1-b],c,v,guess]))
    print("phase", trace[[0,len(FIRST),-1],2], "changed split", split[2])


def memory():
    # Full referee comparison, also with a coherent change of its basis.
    w = exchange()
    i = np.eye(64)
    q = np.exp(2j*pi*np.outer(np.arange(64),np.arange(64))/64)/8
    for sign in (-1,1):
        p = (i+sign*w)/2
        for u in (i, q):
            actual, independent = p@u/sqrt(32), i@u/8
            for v in (actual, independent):
                for side in (0,1):
                    z = v.reshape(8,8,64).swapaxes(0,side).reshape(8,-1)
                    assert np.linalg.norm(z@z.conj().T-np.eye(8)/8)<2.e-14
            assert np.linalg.norm(sign*w@actual-actual)<1.e-14
            assert abs(np.linalg.norm(sign*w@independent-independent)-sqrt(2))<1.e-14
            for segment,b in ((FIRST,1),(SECOND,0)):
                theta, = [a for sender,_,a in segment if sender==b]
                # In L the guessed reverse signal is zero. In K the actual
                # signal is present. The signs may depend on the retained keys.
                eta = np.diag([sqrt(.13),sqrt(.87)])
                spare = np.diag([sqrt(.27),sqrt(.73)])
                resource = np.kron(eta,spare).reshape(-1)
                for key in (-1,1):
                    correct = np.array([cos(theta),key*sin(theta)])
                    blank = np.array([1.,0.])
                    left = np.kron(np.kron(resource,blank),actual.ravel())
                    right = np.kron(np.kron(resource,correct),actual.ravel())
                    assert abs(np.vdot(left,right)-cos(theta))<2.e-13
                    assert abs(np.linalg.norm(left-right)-2*sin(theta/2))<2.e-13
                    # Replacing the actual segment after multiplying by
                    # the support phase disagrees off the real input.
                    wrong = np.kron(np.kron(resource,correct),(sign*w@independent).ravel())
                    other = np.kron(np.kron(resource,blank),independent.ravel())
                    assert abs(np.vdot(other,wrong))<2.e-13
    print("two signs, two referee bases, support reflection distance 0 vs sqrt(2)")


def comparison():
    # One possible nonidentical choice of replacement at the common boundary.
    # An extra half pair initially prepared at the entrance on the left
    # crosses to the right during FIRST. Another goes back during SECOND.
    # For this independent change in the work profile, always contract the
    # same two resources on both sides of the turn.
    prior = np.diag(np.sqrt([.13,.87]))
    first = np.diag(np.sqrt([.27,.73]))
    second = np.diag(np.sqrt([.5,.5]))
    delta = .013
    rot = np.array([[cos(delta),-sin(delta)],[sin(delta),cos(delta)]])
    guess_errors = []
    for segment,b in ((FIRST,1),(SECOND,0)):
        bundle = np.kron(np.kron(prior,first),second).ravel()
        moved = np.kron(np.kron(prior,first@rot),second).ravel()
        theta, = [t for a,_,t in segment if a==b]
        past = [] if b == 1 else FIRST
        change = record(past+segment[:1])-record(past)
        v = (change[1-b]-change[b])/2
        isolated = ent(np.array([cos(theta)**2,sin(theta)**2]))/2
        if b == 0:
            assert 0 < v < isolated/2
        else:
            assert abs(v-isolated)<2.e-14
        # If the wrong sends were removed, the proposed lower overlap
        # for the calculated opposite-direction cost could fail.
        assert np.prod([cos(t) for a,_,t in segment if a!=b]) < 2**(-v)
        d = np.linalg.norm(bundle-moved)
        error = np.linalg.norm(np.kron(bundle,[1.,0.])-
                               np.kron(moved,[cos(theta),sin(theta)]))
        assert error <= d+sqrt(2*(1-2**(-v)))+1.e-13
        # The 4/3 squared transfer is unchanged by this extra work.
        for sign in (-1,1):
            operator = np.diag(np.repeat([1.,-1.],4))
            p = np.exp(1j*delta*np.diag(operator))
            q = np.exp(1j*delta*sign*np.diag(operator))
            difference = np.diag((p[:,None]-q).ravel())
            rho = (np.eye(64)+sign*exchange())/64
            d0 = np.linalg.norm(difference)/8
            d1 = np.trace(difference@rho@difference.conj().T).real**.5
            assert abs(d0**2-4*d1**2/3)<1.e-13
            # Overlap now includes different side resources, a guessed
            # signal and the two separate tag changes.
            a = np.vdot(bundle,moved).real*cos(theta)
            da, db = [np.sqrt(2*(1-a*(1-d**2/2))) for d in (d0,d1)]
            assert da <= np.sqrt(4/3)*db+1.e-13
            guess_errors.append(da)
    print("two directed estimates, with distinct work", np.array(guess_errors))


if __name__ == '__main__':
    turn()
    memory()
    comparison()
