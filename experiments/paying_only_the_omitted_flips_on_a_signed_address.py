"""A noise comparison without changing the selected bits of the signed test.

At each of the six edges of K4 the row chooses one of two data bits.
The two prints differ at one affine constant. --full includes both
complete odd-power prints, shuffled with signed physical names.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random
from sys import argv
from unittest.mock import patch

from repairing_the_helpers_after_changing_an_old_pad import (
    bit, loss, physical, rename, root_characters, ternary,
)

E = list(combinations(range(4),2))
STARS = [tuple(i for i,e in enumerate(E) if v in e) for v in range(4)]
MASK = [sum(1<<i for i in t) for t in STARS]
N = len(E)
R = 1 << (3*N)
ALL = (1<<R)-1


def parity(x):
    return x.bit_count()%2


def density(x):
    return 1+sum((-1)**(parity(x&a)^(v==0)) for v,a in enumerate(MASK))


def moment():
    d = [density(x) for x in range(1<<N)]
    assert Counter(d)=={3:32,-1:32}
    def test(m):
        return sum(w*(-1)**parity(x&m) for x,w in enumerate(d))
    small = [0]+[1<<i for i in range(N)]
    for a,b in product(small,repeat=2):
        assert test(a^b)==64*(a==b)
    assert test(MASK[0])==-64
    assert all(test(x)==64 for x in MASK[1:])
    print("signed logical density, degree-one Gram entries",sorted(Counter(d).items()),len(small)**2)


def inclusion():
    # Re-expand the detector by Walsh labels and independently enumerate
    # all selected noise masks. Use integer weights throughout before division.
    eps = Fraction(1,32)
    # Even one flip at an odd star may make the ordinary loss nonzero.
    fp = (1-eps)**N
    for a in range(N+1):
        weights = Counter()
        for x in range(1<<N):
            if x.bit_count()>a:
                continue
            s = x
            while True:
                weights[s] += Fraction((-1)**(s.bit_count()+x.bit_count()),1<<x.bit_count())
                if not s:
                    break
                s = (s-1)&x
        tail = selected = 0
        for y in range(1<<N):
            t = y.bit_count()
            f = sum(w*(-1)**parity(x&y) for x,w in weights.items())
            assert f==((-1)**a*comb(t-1,a) if t else 1)
            prob = eps**t*(1-eps)**(N-t)
            if t:
                tail += prob*f**2
            # Conditional signed loss equals the number of odd hits.
            hits = sum(parity(y&mask) for mask in MASK)
            residual = sum(Fraction(density(v),64)*
                           sum(parity((y^v)&b)^(i==0) for i,b in enumerate(MASK))
                           for v in range(64))
            assert residual==hits
            selected += prob*f**2*residual
        assert selected<=4*tail
        assert tail<=8**N*eps**(a+1)
        if a==0:
            assert selected==2*(1-(1-2*eps)**3)>0
        if a==N:
            assert not selected and not tail
        print("degree, no-flip mass, omitted square mass/no-flip, signed loss/no-flip",
              a,fp,tail/fp,selected/fp)


class Pointers:
    def __init__(self):
        # 1 is the inner switch. Six pointers precede twelve data bits.
        self.rows = []
        self.val = [0,ALL]
        self.kind = [None,"constant"]
        for i in range(3*N):
            n = 1<<i
            self.val.append((ALL//((1<<n)+1))<<n)
            self.kind.append("selector" if i<N else "data")
        def clause(*c):
            self.rows.extend(ternary(c,len(self.val)-1))
        for i in range(2,len(self.val)):
            clause(1,-i)

        def both(x,y):
            j = len(self.val)
            self.val.append(self.get(x)&self.get(y))
            assert all(self.kind[abs(i)]!="data" for i in (x,y))
            self.kind.append("selector")
            clause(-j,x)
            clause(-j,y)
            clause(j,-x,-y)
            return j

        def diff(x,y):
            j = len(self.val)
            assert self.kind[x]==self.kind[y]=="data"
            self.val.append(self.get(x)^self.get(y))
            self.kind.append("data")
            for s,t in product((1,-1),repeat=2):
                clause(s*x,t*y,-s*t*j)
            return j

        def ptr(i,a):
            return (2+i)*(2*a-1)

        def data(i,a):
            return 2+N+2*i+a

        self.selected = [(self.get(ptr(i,0))&self.get(data(i,0)))|
                         (self.get(ptr(i,1))&self.get(data(i,1))) for i in range(N)]
        for v,(i,j,k) in enumerate(STARS):
            for a in range(2):
                l = both(1,ptr(i,a))
                for b in range(2):
                    h = both(l,ptr(j,b))
                    x = diff(data(i,a),data(j,b))
                    for c in range(2):
                        gate = both(h,ptr(k,c))
                        y = data(k,c)
                        if v==0:
                            y = -y
                        clause(-gate,-x,y)
                        clause(-gate,x,-y)
        self.n = len(self.val)-1
        assert loss(self.rows,0)==0

    def get(self,i):
        return self.val[abs(i)]^(ALL if i<0 else 0)

    def check(self):
        seen = [0]*5
        signed = []
        for v,t in enumerate(STARS):
            a,b,c = (self.selected[i] for i in t)
            bad = a^b^c^(ALL if not v else 0)
            signed.append(bad)
            seen[v+1] = (seen[v]&bad) if v else bad
        three = 0
        for a,b,c in combinations(signed,3):
            three |= a&b&c
        assert three.bit_count()==R//2 and not seen[4]
        count = [ALL,0,0,0]
        for row in self.rows:
            assert len(set(map(abs,row)))==3
            i,j,k = row
            bad = ALL^(self.get(i)|self.get(j)|self.get(k))
            if bad:
                assert not count[3]&bad
                assert self.mass(bad,three)==0
                for p in range(3,0,-1):
                    count[p] = (count[p]&~bad)|(count[p-1]&bad)
                count[0] &= ~bad
        assert count==[0,ALL^three,0,three]
        print("old names, rows, selected assignments, loss histogram",
              self.n,len(self.rows),R,[(j,a.bit_count()) for j,a in enumerate(count) if a])
        return three

    @staticmethod
    def mass(event,three):
        return 3*(event&~three).bit_count()-(event&three).bit_count()


def prints(b,three,delta,full):
    rng = Random(1878)
    cols = [rng.getrandbits(25) for _ in range(b.n+1)]
    cols[0] ^= delta
    true = physical.fold(cols[0])
    address = []
    for j in range(5):
        m = ALL*((true>>j)&1)
        for i,x in enumerate(cols[1:],1):
            if (physical.fold(x)>>j)&1:
                m ^= b.val[i]
        address.append(m)
    V0 = [0]*(b.n+1)
    masses = []
    for z in range(32):
        event = ALL
        for j,m in enumerate(address):
            event &= m if (z>>j)&1 else ALL^m
        masses.append(b.mass(event,three))
        # Alternate the number of failed old predicates for the replay.
        j = event&(three if z%2 else ALL^three)
        assert j
        idx = (j&-j).bit_length()-1
        assert density(sum(((m>>idx)&1)<<h for h,m in enumerate(b.selected)))==(3,-1)[z%2]
        for i,m in enumerate(b.val[1:],1):
            if m>>idx&1:
                V0[i] |= physical.PAIRS[z]
    assert sum(masses)==R and min(masses)>0

    def data(seed,paired):
        return (),cols,V0,[0]*(b.n+1),b.rows

    pad = 3072
    with patch.object(physical,"encoding",data), patch.object(physical,"PAD",pad):
        V,M,src,_=physical.make(1878,False)
    assert src[2]==true
    print("address, signed mass range, total",true,min(masses),max(masses),sum(masses))
    if not full:
        n,rows = len(V)-1,src[0]
    else:
        late = physical.late
        with patch.object(late,"PAD",pad):
            F,_ = late.circuit(400,source=lambda:src)
        physical.symbolic(F,V,M)
        n,rows = F.full()
        assert not any(M) and n==len(V)-1

    perm,signed=rename(n,rows,Random(1878+delta))
    lit = [0]*(2*n+1)
    for i,j in enumerate(perm[1:],1):
        lit[j] = V[i]
        lit[-j] = V[i]^physical.ALL
    hist = Counter()
    for x,y,z in signed:
        assert abs(x)!=abs(y) and abs(y)!=abs(z) and abs(z)!=abs(x)
        bad = physical.ALL^(lit[x]|lit[y]|lit[z])
        if bad:
            hist[bad] += 1
    losses = [sum(v*((a>>j)&1) for a,v in hist.items()) for j in range(66)]
    assert losses==[0,0]+[1,1,3,3]*16
    print("sites, rows, genuine and comparison loss frequencies",
          n,len(signed),losses[:2],sorted(Counter(losses[2:]).items()))
    if not full:
        return

    selected = 0
    for i in range(8):
        if (root_characters()>>i)&1:
            selected ^= lit[abs(perm[F.tags[i,i]])]
    diff = (selected^(selected>>1))&(physical.ALL//3)
    assert (diff&1)==((diff>>(2+2*true))&1)
    assert all((diff>>(2+2*z))&1==1-(z&1) for z in range(32))
    print("diagonal parity separates true, formal, normalized signed addresses",
          diff&1,(diff>>2).bit_count(),Fraction((diff>>2).bit_count(),32))

    # Include the clamped branch. At its arbitrary pointer and data
    # inputs all derived AND triggers are zero. The number of failed
    # implications is the input Hamming weight. The opposite branch
    # has the stored loss one or three. The value of the canonical
    # slack matrix is four times (loss + separation - 3/4).
    paid = 0
    for z in range(32):
        if (diff>>(2+2*z))&1:
            tag = ALL
            for j,m in enumerate(address):
                tag &= m if (z>>j)&1 else ALL^m
            paid |= tag
    score = 4*b.mass(paid,three)-3*R
    score += 4*(b.mass(ALL^three,three)+3*b.mass(three,three))
    assert score==-R

    # Independently replay the early gates with the switch off.
    base = ALL*((true&1)==0)
    for i,c in enumerate(cols[1:],1):
        if i==1 or (i>1+3*N and b.kind[i]=="selector"):
            continue
        if physical.fold(c)&1:
            base ^= b.val[i]
    assert (base&1)==(diff&1)
    bits = (base.to_bytes(R//8,"little"),three.to_bytes(R//8,"little"),
            paid.to_bytes(R//8,"little"))
    def read(i,w):
        return (bits[i][w//8]>>(w%8))&1
    worst_off = min(4*(w.bit_count()+read(0,w))-3 for w in range(R))
    # Each early false predicate contributes one actual failed clause.
    worst_on = min(4*(1+2*read(1,w)+read(2,w))-3 for w in range(R))
    assert (worst_off>=0)==(diff&1==1)
    assert worst_on>=1
    print("active signed slack, active minimum, clamped minimum",
          Fraction(score,4*R),Fraction(worst_on,4),Fraction(worst_off,4))


if __name__=="__main__":
    moment()
    inclusion()
    b = Pointers()
    three = b.check()
    for delta in (0,1):
        prints(b,three,delta,"--full" in argv)
