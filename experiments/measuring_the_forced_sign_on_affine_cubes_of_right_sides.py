"""Exact uniformity moments for the actual forced-sign history.

The reader need not propose a witness. A zero entry is an empty or flexible
test, not a promised answer. All expectations here keep the original
right-side denominator, and the tag signs use the printed field.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, prod, sqrt
from random import Random
import numpy as np

from one_activation_body_for_all_hashes_and_parity_masks import Alphabet, HashBody, parity
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify


def xor(xs):
    out = 0
    for u in xs:
        out ^= u
    return out


def pivots(xs):
    basis = {}
    for x in xs:
        while x:
            j = x.bit_length()-1
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return basis


def fit(tags, targets):
    rows = pivots((tag<<1) ^ y for tag,y in zip(tags,targets,strict=True))
    assert 0 not in rows
    mask = 1
    for j in sorted(rows):
        mask |= parity(mask & rows[j]) << j
    mask >>= 1
    assert all(parity(mask&t)==z for t,z in zip(tags,targets))
    return mask


def affine(H,x):
    return sum(parity(h&x)<<j for j,h in enumerate(H))


class Signed:
    def __init__(self,k,m,seed,full=False):
        rng = Random(seed)
        self.k,self.n,self.m,self.Q = k,3*k,m,1<<m
        self.gauge = rng.getrandbits(self.n)
        self.rows = [tuple((3*i+j+1)*(-1)**(v ^ (self.gauge>>(3*i+j)&1))
                           for j,v in enumerate(z))
                     for i in range(k) for z in product(range(2), repeat=3) if sum(z)!=1]
        self.good = [self.lift(z) for z in product((1,2,3),repeat=k)]
        t = max(3,self.n.bit_length()**2-1)
        field = Alphabet(self.n)
        self.tags = dict((x,field.tag(x,t)) for x in self.good)
        for _ in range(2000):
            H = [rng.getrandbits(self.n) for _ in range(m)]
            if not full or len(set(affine(H,x) for x in self.good)) == self.Q:
                break
        else:
            raise AssertionError('no test matrix')
        self.set_rows(H)

    def set_rows(self,H):
        self.H = H
        self.cells = [[] for _ in range(self.Q)]
        for x in self.good:
            self.cells[affine(H,x)].append(x)

    def lift(self,syms):
        return self.gauge ^ sum((7^(5*(v&1))^(6*(v>>1))) << (3*j)
                                for j,v in enumerate(syms))

    def sign(self,h,z=0):
        g = []
        for words in self.cells:
            signs = {(-1)**(parity(self.tags[x]&h)^z) for x in words}
            g.append(signs.pop() if len(signs)==1 else 0)
        return g

    def probe(self,h,selected):
        # The actual printed bodies and trial words, not just tag bits.
        body = HashBody(self.n,self.rows)
        hits = 0
        for b,z in product(selected,range(2)):
            rows = [2*r+(b>>j&1) for j,r in enumerate(self.H)]
            fixed = body.history(self.m,4,rows+[0]*(body.q-1-self.m),h,z)
            passed = set()
            for x in self.cells[b] or [self.good[0]]:
                for j,trial in enumerate(public_rows(body,None,fixed)):
                    ok = verify(body,fixed,j,trial,body.complete(fixed,j,[x]))
                    assert ok == (affine(self.H,x)==b and j==parity(self.tags[x]&h)^z)
                    hits += 1
                    if ok:
                        passed.add((-1)**j)
            assert self.sign(h,z)[b] == (min(passed) if len(passed)==1 else 0)
        return body.n,hits

    def mask_moment(self,bs,odd):
        # Integrate the uniform mask exactly. Every live bucket requires
        # equal labels, and the product fixes one extra character.
        rows, target = [],0
        for b in set(bs):
            tags = [self.tags[x] for x in self.cells[b]]
            if not tags:
                return F(0)
            rows.extend(x^tags[0] for x in tags[1:])
            if odd:
                target ^= tags[0]
        r = len(pivots(rows))
        return F(int(len(pivots(rows+[target]))==r),1<<r)


def cube(base,steps):
    values = [base]
    for a in steps:
        values += [x^a for x in values]
    return values


def cube_weights(q,d):
    # Count repeated endpoints and full-dimension cubes separately.
    ways = Counter()
    for a in product(range(q),repeat=d):
        origins = cube(0,a)
        for b in range(q):
            ways[frozenset(x^b for x in origins)] += 1
    assert sum(ways.values()) == q**(d+1)
    for cell,count in ways.items():
        r = len(cell).bit_length()-1
        assert count == len(cell)*prod((1<<d)-(1<<i) for i in range(r))
    return ways


def uniformity(g,d):
    if d == 0:
        return F(sum(g),len(g))
    return sum(uniformity([v*g[j^h] for j,v in enumerate(g)],d-1)
               for h in range(len(g)))/len(g)


def small():
    c = Signed(2,3,414)
    assert len(pivots(c.tags.values())) == 9
    histories = []
    for labels in product(range(2),repeat=9):
        h = fit(c.tags.values(),labels)
        g = c.sign(h)
        assert c.sign(h,1) == [-s for s in g]
        histories.append(g)
    vals = np.array(histories,dtype=int)
    for d in range(1,5):
        ways = cube_weights(c.Q,d)
        count = F(0)
        for bs,mult in ways.items():
            odd = len(bs)==1<<d
            signs = vals[:,list(bs)]
            exact = c.mask_moment(bs,odd)
            assert exact == F(int(np.prod(signs if odd else signs**2,axis=1).sum()),len(vals))
            if odd:
                assert exact==0
            count += exact * mult
        print("2 cells, 512 tag patterns, dimension",d,"moment",count / c.Q**(d+1))
    print("width 3 loads",[len(x) for x in c.cells], "direct signed calls",c.probe(37,range(8)))


def extra():
    # Degree four in the field coordinates. All 32 tags of an affine
    # 5-flat XOR to zero although the extra tag in one bucket differs.
    c = Signed(5,9,101)
    assert c.n.bit_length()**2-1 == 15
    u = [5<<(3*j) for j in range(5)]
    v = [6<<(3*j) for j in range(5)]
    d = xor(u)
    # Public rows identify the five first bits modulo their joint flip
    # and measure all second bits. The signed offset can be nonzero.
    H = [1<<(3*j) for j in range(5)] # toggled by 5, not by 6
    c.set_rows([x^H[0] for x in H[1:]]+[2<<(3*j) for j in range(5)])
    seeds = cube(c.lift([1]*5),v)
    bs = [affine(c.H,x) for x in seeds]
    assert len(set(bs))==32
    assert affine(c.H,d)==0
    assert Counter(len(c.cells[b]) for b in bs)==Counter({1:31,2:1})
    assert xor(c.tags[x] for x in seeds)==0
    assert len(pivots(c.tags[x] for x in seeds))==31
    last = next(x for x in seeds if len(c.cells[affine(c.H,x)])==2)
    alt = last ^ d
    assert alt in c.cells[affine(c.H,last)]
    assert c.tags[alt]^c.tags[last]
    assert c.mask_moment(bs,True)==F(1,2)
    reps = [c.tags[x] for x in seeds]+[c.tags[alt]]
    assert len(pivots(reps)) == 32
    h0 = fit(reps,[0]*33)
    h1 = fit(reps,[0]*32+[1])
    assert prod(c.sign(h0)[b] for b in bs)==1
    assert prod(c.sign(h1)[b] for b in bs)==0
    choice = [affine(c.H,last)]
    print("32 vertices, 31 singleton, one double, tag rank 31 then 32, signed moment",
          c.mask_moment(bs,True),"full trial switch",c.probe(h0,choice),c.probe(h1,choice))


def operator_check():
    c = Signed(3,3,71,full=True)
    signs = [int(affine(c.H,x)==7) for x in c.good]
    mask = fit(c.tags.values(),signs)
    g = c.sign(mask)
    assert g == [1]*7+[-1] and all(c.cells)
    # A Clifford answer reflection with noncommuting translates, and
    # a freely chosen initial vector maximizing this signed score.
    H = np.array([[1.,1.],[1.,-1.]])/sqrt(2)
    U = np.kron(np.eye(4)[[0,1,3,2]],H)
    X = np.array([np.eye(8)[np.arange(8)^a] for a in range(8)])
    E = np.eye(8)
    assert np.allclose(U@U,E)
    def orbit(M):
        return X @ M @ X
    def bound(M,f,r):
        now = orbit(M)
        norm = np.linalg.norm(sum(a*v for a,v in zip(f,now))/len(f),2)
        if r == 0:
            assert np.allclose(M,M[0,0]*E)
            assert abs(norm-abs(float(F(sum(f),len(f))))) < 1.e-10
        else:
            grad = now @ M.conj().T
            children = [bound(N,[a*f[y^h] for y,a in enumerate(f)],r-1)
                        for h,N in enumerate(grad)]
            assert norm*norm <= sum(children)/len(children)+1.e-10
        return norm
    now = orbit(U)
    assert max(np.linalg.norm(U@v-v@U,2) for v in now)>1.9
    M = sum(a*v for a,v in zip(g,now))/8
    eig,B = np.linalg.eigh(M)
    psi = B[:,np.argmax(eig)]
    ans = sum(a * np.vdot(X[i]@psi,U@X[i]@psi) for i,a in enumerate(g))/8
    assert abs(ans-max(eig))<1.e-10
    val = bound(U,g,2)
    exact = uniformity(g,3)
    assert exact == F(11,32) and val**8 < float(exact)
    # A large idle spectator hides the failure of a normalized trace test.
    # Compare the two balanced answer observables, factored by Z_answer.
    spectator = 1<<16
    rare = np.ones((spectator,8))
    rare[0] = g
    dist2 = F(int(np.sum((rare-1)**2)),rare.size)
    assert dist2 == F(1,2*spectator)
    assert np.mean(rare[0]*g)==1
    print("noncommuting",round(val,9),"chosen state",round(float(ans),9),
          "cube third",exact,"lookup mean 1, normalized error squared",dist2)
    print("cubic mask printed",c.probe(mask,[0,7]))


def occupancy():
    # Average over every actual action on the paired domain, retaining
    # repeated rows and every constant. Independent-bin factorial moments
    # agree through three points; at four, the first XOR correction appears.
    v = [a+(b<<2) for a,b in product((1,2,3),repeat=2)]
    W = len(v)
    r4 = sum(xor(z)==0 for z in combinations(v,4))
    assert r4>0
    for m in (1,2,3):
        Q = 1<<m
        sums = [0]*7
        count = 0
        for H in product(range(16),repeat=m):
            loads = Counter(affine(H,x) for x in v)
            count += Q
            for b in range(Q):
                n = loads[b]
                for j in range(7):
                    sums[j] += prod(n-i for i in range(j))
        assert count == Q**5
        for j in range(1,7):
            delta = F(sums[j],count)-F(prod(W-i for i in range(j)),Q**j)
            if j<4:
                assert delta==0
            elif j==4:
                assert delta==factorial(4)*r4*F(Q-1,Q**4)
            else:
                assert delta>0
        print("rows",m,"histories",count,"fourth factorial excess",factorial(4)*r4*F(Q-1,Q**4))


def large():
    # Explicit large-field test with no circuit enumeration. All the
    # following powers of two are rounded outwards, using e < 11/4.
    k = 2**22
    r = 8
    L = 1<<(r+1)
    j = 96
    n = 3*k
    t = n.bit_length()**2-1
    q = 1<<(n+1).bit_length()
    assert k==4194304 and t>=j and q==2**24
    # mu >= 16j. Use exact factorial moment, mgf and compensation prices.
    independent = 2*F(11,4)**j*factorial(2*j)*F(4,16*j*j)**j
    assert independent < F(1,2**115)
    # E <= 2^(-k/3), errors in the 2j-th centered moment.
    assert 7**3*2 < 9**3
    assert 12*j*j+4*j-k//3 <= -115
    tail = F(2,2**115)+F(1,2**(j-1))
    # mu < 16j. e^(mu L) <= 2^(24j L); collision <= L*16j/3^k.
    assert F(11,4)**2 < 8
    assert 24*j*L-k//3 <= -117*L
    assert (16*j*L).bit_length()-k <= -117*L
    conditional = F(32*q,3)*(tail+F(1,2**116))
    assert conditional < F(1,2**67)
    print("letters",k,"level",r,"conditional bound",float(conditional))


if __name__ == "__main__":
    small()
    extra()
    operator_check()
    occupancy()
    large()
