"""A private live copy of each clause, with intermediate routing data.

The reduced formula uses all eight forbidden corners on three old bits.
All selected occurrences agree. Each inactive clause passes and each
unused buffer route has its own coin, shared by its two endpoints. --full includes
the complete signed odd-power printer and every alias.
"""
from collections import Counter
from functools import cache
from itertools import product
from random import Random
from sys import argv
from unittest.mock import patch

from repairing_the_helpers_after_changing_an_old_pad import bit, loss, physical, rename, ternary
from ranks_of_the_quadratic_checks_up_to_a_first_failure import rank


class Live:
    def __init__(self,w):
        self.w,self.q = w,1<<w
        self.n,self.rows = 1,[]
        self.controls,self.data,self.gates = {},{},[]
        q = self.q
        def fresh():
            self.n += 1
            return self.n

        def clause(*row):
            self.rows.extend(ternary(row,max(3,self.n)))

        def private():
            x = fresh()
            clause(1,-x)
            return x

        @cache
        def conjunction(a,b):
            v = fresh()
            self.gates.append((v,a,b))
            clause(-v,a)
            clause(-v,b)
            clause(v,-a,-b)
            return v

        def decode(bits):
            # Shared binary tree of ANDs, O(2**len(bits)) gates.
            names = [-bits[0],bits[0]]
            for y in bits[1:]:
                names = [conjunction(x,s) for s in (-y,y) for x in names]
            return names

        for j in range(8):
            self.controls[j]=[private() for _ in range(w)]
            for a in range(q):
                lits = []
                for i in range(3):
                    x = self.data[j,i,a]=private()
                    lits.append(-x if j>>i&1 else x)
                x,y,z = lits
                g = conjunction(1,-x)
                clause(-g,y,z)
        def equal(h,x,y):
            clause(-h,x,-y)
            clause(-h,-x,y)

        active = [decode(self.controls[j]) for j in range(8)]
        self.buffers = []
        for j in range(7):
            u,v = self.controls[j],self.controls[j+1]
            offset = []
            for a,b in zip(u,v):
                c = fresh()
                self.gates.append((c,a,b,"xor"))
                for l,r in product((1,-1),repeat=2):
                    clause(l*a,r*b,-l*r*c)
                offset.append(c)
            shift = decode(offset)
            for i in range(3):
                left = [private() for _ in range(q)]
                right = [private() for _ in range(q)]
                self.buffers.append((j,i,left,right))
                for a in range(q):
                    equal(active[j][a],self.data[j,i,a],left[a])
                    equal(active[j+1][a],self.data[j+1,i,a],right[a])
                    for g in range(q):
                        equal(shift[g],left[a],right[a^g])
        assert all(len(set(map(abs,row)))==3 for row in self.rows)

    def substitute(self,rng,off=False,chosen=None):
        q = self.q
        choices = ([0]*8 if off else chosen if chosen is not None
                   else [rng.randrange(q) for j in range(8)])
        P = [None]*(self.n+1)
        P[1] = (int(not off),0)
        c = 3
        def coin():
            nonlocal c
            if off:
                return (0,0)
            c += 1
            return (0,1<<(c-1))
        def site(i,a,b):
            if off:
                return (0,0)
            return (0,1<<i) if a==b else coin()
        for j,s in enumerate(choices):
            for k,x in enumerate(self.controls[j]):
                P[x] = (s>>k&1,0)
            for a in range(q):
                forced = rng.randrange(3)
                for i in range(3):
                    P[self.data[j,i,a]] = ((1-(j>>i&1),0) if
                        not off and a!=s and i==forced else site(i,a,s))
        for j,i,left,right in self.buffers:
            shift = choices[j]^choices[j+1]
            for a in range(q):
                P[left[a]] = P[right[a^shift]] = site(i,a,choices[j])
        for x,y,z,*kind in self.gates:
            a,b = P[abs(y)]
            s,t = P[abs(z)]
            a ^= int(y<0)
            s ^= int(z<0)
            assert not b or not t
            P[x] = (a^s,b^t) if kind else (a*s,a*t+s*b)
        assert None not in P[1:]
        return [(0,0)]+P[1:],c

    def word(self,P,u):
        return sum((x^((m&u).bit_count()%2))<<(i-1)
                   for i,(x,m) in enumerate(P[1:],1))


def residue(columns,P):
    vals = []
    for c in columns:
        v=0
        while c:
            p = c & -c
            v ^= P[p.bit_length()][1]
            c -= p
        vals.append(v)
    return rank(vals)-rank(x>>3 for x in vals)


def compare(live):
    rng = Random(131)
    P,c = live.substitute(rng,True)
    assert c==3
    assert loss(live.rows,live.word(P,0))==0
    # Probe slot zero of both sides. If every transition used the
    # same public slot and it was always live, this would read all bits.
    cols = [1<<(buf[0]-1) for _,_,l,r in live.buffers[:3] for buf in (l,r)]
    dense = [rng.getrandbits(live.n) for _ in range(20)]
    stats = Counter()
    ntrial = 0
    for x,y in product(range(live.q),repeat=2):
        P,c = live.substitute(rng,chosen=[x,y]+[rng.randrange(live.q) for _ in range(6)])
        d = residue(cols,P)
        assert d==3*int(x==0 or y==0)
        stats[d,residue(dense,P)] += 1
        for z in range(8):
            u = (rng.getrandbits(c)&~7)+z
            word = live.word(P,u)
            assert loss(live.rows,word)==1
            ntrial+=1
    print("live lanes, positions, printed rows, evaluations, buffer/dense residues",
          live.q,live.n,len(live.rows),ntrial,sorted(stats.items()))


def pivot_test():
    # All linear subspaces on six slots. Each of three pairs has one
    # uniformly chosen live slot, with the other an independent coin.
    spaces = {frozenset({0})}
    for i in range(1,64):
        spaces |= {V | frozenset(x^i for x in V) for V in spaces}
    assert len(spaces)==2825
    cases = tight = strict = 0
    for V in spaces:
        pivots = 0
        for x in V:
            if x:
                pivots |= 1<<(x.bit_length()-1)
        assert 1<<pivots.bit_count()==len(V)
        budget = 0
        for values in product((0,1),repeat=3):
            L = sum(1<<(j*2+v) for j,v in enumerate(values))
            residual = sum(1 for x in V if not x&~L).bit_length()-1
            count = (pivots&L).bit_count()
            assert residual<=count
            budget += count
            tight += int(residual==count)
            strict += int(residual<count)
            cases += 1
        assert budget==4*pivots.bit_count()
    print("binary spaces, pivot tests, exact, slack",len(spaces),cases,tight,strict)



def symbolic_lift(F,V,M):
    """Propagate both parts, taking a signed terminal index by magnitude."""
    V.extend([0]*(F.last-F.n))
    M.extend([0]*(F.last-F.n))

    def get(x):
        return V[abs(x)]^(physical.ALL if x<0 else 0)

    for i,(op,args) in F.ops.items():
        a = args[0]
        if op=="fix":
            V[i] = physical.ALL*a
        elif op=="copy":
            V[i],M[i] = get(a), M[abs(a)]
        elif op=="xor":
            _,b = args
            V[i],M[i] = get(a)^get(b),M[abs(a)]^M[abs(b)]
        else:
            _,b = args
            assert op=="and" and not (M[abs(a)] or M[abs(b)])
            V[i] = get(a)&get(b)
    for p,j in F.tags.items():
        a,b = F.base[p],F.delta[p]
        assert not (M[abs(a)] or M[abs(b)])
        V[j] = get(a)^(get(b)&physical.SECOND)
    assert any((V[j]^(V[j]>>1))&1 for j in F.tags.values())


def reduced(hw,full=False):
    rng = Random(1878)
    b = Live(2)
    cols = [rng.getrandbits(25) for _ in range(b.n+1)]

    def address(w):
        ret = cols[0]
        for j in range(1,b.n+1):
            if bit(w,j):
                ret ^= cols[j]
        return physical.fold(ret)

    off = b.word(b.substitute(rng,True)[0],0)
    assert off and not loss(b.rows,off)
    cols[(off&-off).bit_length()] ^= hw
    true = address(off)
    table = {}
    for _ in range(1024):
        P,c = b.substitute(rng)
        w = b.word(P,rng.getrandbits(c))
        table.setdefault(address(w),w)
        if len(table)==32:
            break
    assert len(table)==32
    val = [0]+[3*bit(off,j)+sum(physical.PAIRS[z]*bit(x,j) for z,x in table.items())
               for j in range(1,b.n+1)]

    def data(seed,paired):
        return (),cols,val,[0]*len(val),b.rows

    pad = 10496
    with patch.object(physical,"encoding",data), patch.object(physical,"PAD",pad):
        V,M,src,_ = physical.make(1878,False)
    assert src[2]==true
    start = 9+physical.early.B
    end = start+b.n-1
    M[start:end+1] = [1<<j for j in range(b.n)]
    # The terminal readings are parameters of each affine lift. The
    # supplied sums immediately before each equality retain all old masks.
    pos = end+5
    for j,t in enumerate(physical.early.TAPS):
        tot = 0
        leaves = []
        for a in range(j*5,(j+1)*5):
            pos += 1
            m = 0
            for i in range(1,b.n+1):
                pos += 1
                if (cols[i]>>a)&1:
                    m ^= 1<<(i-1)
                M[pos] = m
            leaves.append(m)
        for x in leaves:
            pos += 1
            tot ^= x
            M[pos] = tot
        assert M[t]==0 and V[t]==V[pos]
    if full:
        late = physical.late
        with patch.object(late,"PAD",pad):
            F,_ = late.circuit(400,source=lambda:src)
        symbolic_lift(F,V,M)
        n,rows = F.full()
    else:
        n,rows = len(V)-1,src[0]
    perm,signed = rename(n,rows,Random(1878+hw))
    assert n==len(V)-1
    lit = [0]*(2*n+1)
    masks = [0]*(n+1)
    for i,j in enumerate(perm[1:],1):
        masks[abs(j)] = M[i]
        lit[j],lit[-j] = V[i],V[i]^physical.ALL
    counts = Counter()
    for x,y,z in signed:
        assert abs(x)!=abs(y) and abs(y)!=abs(z) and abs(z)!=abs(x)
        bad = (lit[x]|lit[y]|lit[z])^physical.ALL
        if bad:
            counts[bad] += 1
    assert [sum(k*((bad>>i)&1) for bad,k in counts.items())
            for i in range(66)]==[0,0]+[1]*64

    # A random linear observation on the signed print need not be a
    # random linear observation on the old bits. Reduce it exactly.
    dense = []
    for _ in range(20):
        row = rng.getrandbits(n).to_bytes((n+7)//8,"little")
        m = v = 0
        for i in range(n):
            if row[i//8]>>(i%8)&1:
                v ^= lit[i+1]
                m ^= masks[i+1]
        expected = (m&(off^table[true])).bit_count()&1
        assert (v^(v>>(2+2*true)))&3==3*expected
        dense.append(m)
    assert rank(dense)==20
    samples = [b.substitute(rng)[0] for _ in range(100)]
    positions = [1<<(buf[0]-1) for _,_,l,r in b.buffers[:3] for buf in (l,r)]
    observed = Counter((residue(dense,P),residue(positions+dense,P)) for P in samples)
    print("physical sites, clauses, true address, aliases and linear registers, "
          "dense/augmented ranks after contracting coins",
          n,len(signed),true,sum(bool(x) for x in M)-b.n,sorted(observed.items()))


if __name__ == "__main__":
    pivot_test()
    for w in range(1,4):
        compare(Live(w))
    for delta in (0,1):
        reduced(delta,"--full" in argv)
