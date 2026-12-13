"""Independent finite quantum tests for an explicit affine-file disclosure."""

from collections import Counter
from functools import cache
from math import cos, sin, sqrt, pi, acos
from itertools import product

import numpy as np


def sign(x):
    return 1-2*(x.bit_count()%2)


@cache
def walsh(n):
    return np.array([[sign(i&j) for j in range(n)] for i in range(n)])/sqrt(n)


def unitary(n,rng):
    q,_ = np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
    return q


def close(a,b):
    assert np.max(np.abs(a-b))<1e-10


class Board:
    def __init__(self,B,rows,t):
        self.B,self.t = B,t
        self.n,self.m = 1<<len(rows),1<<B
        def dot(x):
            return sum(((x&r).bit_count()%2)<<i for i,r in enumerate(rows))
        self.s = list(map(dot,range(self.m)))
        self.file = []
        for x in range(self.n):
            word = 0
            for j,r in enumerate(rows):
                if x>>j&1:
                    word ^= r
            self.file.append(word)
        self.rep = {}
        for e in range(self.m):
            if e.bit_count()<=t:
                self.rep.setdefault(dot(e),[]).append(e)

    def protected(self,y):
        short = [sign(w&y) for w in range(self.m) if self.s[w]==0 and w.bit_count()<=2*self.t]
        return -1 not in short

    def global_promise(self):
        return all(self.s[w] or w.bit_count()>2*self.t for w in range(1,self.m))


def pair_state(board,rng):
    """Randomize the whole private basis, including half of a mixed two-level record."""
    n = board.n
    p,q = sqrt(.37),sqrt(.63)
    bell = np.array([[p,-q],[q,p]],complex)
    entangle = np.eye(4)[[0,1,3,2]]@np.kron(bell,np.eye(2))
    change = np.kron(unitary(4*n,rng),np.eye(2))
    prep = change@np.kron(np.eye(2*n),entangle)
    prep *= np.exp(2j*pi*rng.random())   # unknown phase of this particular offset preparation
    return change,prep


def disclose(board,y,h,theta,change,rng):
    """Independent reversible purifications agreeing only on what the caller observes."""
    n = board.n
    block = np.zeros((2*n,2*n))
    c,d = cos(theta),(-1)**h*sin(theta)
    rotated = np.array([[c,-d],[d,c]])
    for j in range(n):
        e = board.rep.get(j,[0])[0]    # the model simulates a compiler, by finite search
        block[2*j:2*j+2,2*j:2*j+2] = sign(h*(e&y))*(rotated if j else np.eye(2))
    # Keep a seed record, compute the classical word from it. Randomize unused work,
    # independently at each seed and side. Last qubit is the inert purifying reference.
    junk = np.zeros((4*n,4*n),complex)
    for x in range(n):
        junk[4*x:4*x+4,4*x:4*x+4] = unitary(4,rng)
    switch = junk@np.kron(np.kron(walsh(n),np.eye(2))@block,np.eye(2))
    basis = np.kron(switch,np.eye(2))@change.conj().T
    close(basis.conj().T@basis,np.eye(n*8))
    words = [w^(h*y) for w in board.file]
    return basis,words


def character(board,y,h,suffix,sigma):
    """Pull back a sign computed only from the disclosed list. Use any linear preimage."""
    v,words = suffix
    diagonal = [sign(board.file.index(w^(h*y))&sigma) for w in words]
    return v.conj().T@(np.repeat(diagonal,8)[:,None]*v)


def transcript(board,theta,h,y,prep,suffix,random_caller,rng):
    """Keep the entire address, response and four-level external reference on one call."""
    v,words = suffix
    histories = np.repeat([0,0,0,1,2,4],4)
    a = np.zeros(len(histories),complex)
    if random_caller:
        a = rng.normal(size=len(a))+1j*rng.normal(size=len(a))
        a /= np.linalg.norm(a)
    else:
        a[0],a[13] = 1/sqrt(2),1/sqrt(2)
    # In the response Hadamard basis, each active address shifts the seed before scrambling.
    columns = v@prep[:,[8*board.s[e] for e in histories]]
    total = 0.
    err = (1-cos(theta))/2
    for w in set(words):
        keep = np.repeat(np.array(words)==w,8)
        joint = a[:,None]*columns[keep,:].T
        reduced = joint@joint.conj().T
        pure = a*np.array([sign(w&int(e)) for e in histories])
        flipped = pure*np.where(histories==0,1,-1)
        freq = words.count(w)/board.n
        rho = freq*np.outer(pure,pure.conj())
        bad = freq*np.outer(flipped,flipped.conj())
        close(reduced,(1-err)*rho+err*bad)
        total += np.abs(np.linalg.eigvalsh(reduced-rho)).sum()/2
    assert total<=err+1e-10
    if not random_caller:
        close(total,err)


def run(board,theta,rng,stats,entangled=False):
    n = board.n
    beta = 2*cos(theta)**2-1
    amplitudes = np.zeros((n,board.m,8*n),complex)
    for y in range(board.m):
        if y in board.file:
            a = board.file.index(y)
            for s in range(n):
                amplitudes[s,y,0] = sign(s&a)
                for e in board.rep.get(s,[]):
                    assert sign(y&e)==sign(s&a)
                    stats["row-space"]+=1
            continue
        if not board.protected(y):
            assert any(len({sign(e&y) for e in l})==2 for l in board.rep.values())
            stats["invalid"]+=1
            continue
        change,prep = pair_state(board,rng)
        data = [disclose(board,y,h,theta,change,rng) for h in (0,1)]
        if entangled:
            for h,random_caller in product((0,1),repeat=2):
                transcript(board,theta,h,y,prep,data[h],random_caller,rng)
                stats["disclosed transcripts"]+=1
        for s in range(n):
            U,V = [character(board,y,h,data[h],s) for h in (0,1)]
            idle = prep[:,0]
            # The whole residual vector matters for Fourier inversion.
            amplitudes[s,y] = prep.conj().T@(U@(V@idle))
            for e in board.rep.get(s,[]):
                expected = sign(e&y)
                p = np.linalg.norm(U@idle+expected*(V@idle))**2/4
                close(p,cos(theta)**2 if s else 1)
                close(amplitudes[s,y,0]*expected,beta if s else 1)
                stats["relative signs"]+=1
    if not board.global_promise():
        return
    for s in range(n):
        branch = walsh(board.m)@amplitudes[s]/sqrt(board.m)
        mass = np.sum(np.abs(branch)**2,axis=1)
        close(mass.sum(),1)
        # Always measure an actual candidate, then check both the syndrome and the distance.
        legal = [e for e in range(board.m) if board.s[e]==s and e.bit_count()<=board.t]
        if legal:
            e, = legal
            assert mass[e]+1e-10>=max(0,beta)**2
            if theta==0:
                close(mass[e],1)
            stats["decoded"]+=1
        else:
            assert not any(mass[e]>0 and board.s[e]==s and e.bit_count()<=board.t
                           for e in range(board.m))
            stats["unreachable" if s not in board.s else "too far"]+=1


def main():
    rng,stats = np.random.default_rng(455049),Counter()
    triangle = Board(3,(5,6,3),1)  # redundant seed equation
    for theta in (0,acos(.8),pi/4,pi/3):
        run(triangle,theta,rng,stats,True)
    # Repeated column. One offset stays protected, another distinguishes the collision.
    bad = Board(4,(11,12),1)
    assert bad.s[1]==bad.s[2] and bad.protected(8) and not bad.protected(1)
    # The four columns have weight-four dependence. There are missing weight-one syndromes.
    for theta in (0,acos(.8)):
        run(bad,theta,rng,stats)
        run(Board(4,(9,10,12),1),theta,rng,stats)
        run(Board(5,(17,18,20,24),2),theta,rng,stats)
    assert min(stats[k] for k in ("invalid","too far","unreachable"))>0
    print("private bases and residual vectors",stats,flush=True)


if __name__=="__main__":
    main()
