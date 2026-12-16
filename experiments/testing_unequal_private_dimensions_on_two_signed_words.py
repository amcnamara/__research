"""No affine exchange recognized at a reached leaf, including depth one.

Check the underlying degree-three example on six variables, the exact
counts on two signed layouts, and the subspaces supporting each rank
comparison. The gate and dimension theorem in the note is mathematical.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import polynomial
from forced_public_choices_in_two_activation_halves import ternary
from recovering_a_witness_from_an_unsigned_public_duration import ok, product_gate

# One clause per triple, its unique excluded pattern in scope order.
BAD=(0,5,7,7,3,0,6,0,5,0,7,0,7,2,1,6,4,2,3,7)
CORE=[tuple(-x if mask>>i&1 else x for i,x in enumerate(c))
      for c,mask in zip(combinations(range(1,7),3),BAD,strict=True)]
# All six nonconstant patterns are forbidden. Exactly two solutions.
OLD=[tuple(-j if b>>(j-1)&1 else j for j in (1,2,3)) for b in range(1,7)]


def losses(F,x):
    return sum(not ok([c],x) for c in F)


def core():
    assert [x for x in range(8) if ok(OLD,x)]==[0,7]
    counts=Counter(losses(CORE,y) for y in range(64))
    assert 0 not in counts
    cube=list(combinations(range(1,7),3))
    M=[]
    for t,c in zip(cube,CORE,strict=True):
        assert [m for m in polynomial(c) if len(m)==3]==[t]
        truth=sum(int(not ok([c],y))<<y for y in range(64))
        M.append(truth)
    # Independent test by differences of the truth tables.
    for k,t in enumerate(cube):
        face=[sum(b<<(v-1) for b,v in zip(bits,t,strict=True))
              for bits in product((0,1),repeat=3)]
        assert [j for j,a in enumerate(M) if sum(a>>y&1 for y in face)%2]==[k]
    print("six-bit core",len(CORE),sorted(counts.items()),"degree 3 pivots",len(M))


def group(g):
    # Active shift as affine forms in the six private variables. Bit zero
    # is constant one. All these positions are zero when inactive.
    for i in range(1,7):
        yield from ternary((g,-g-i),g+6)
    for j,(a,b,c) in enumerate(CORE):
        lifted=lambda v:g+v if v>0 else v-g
        t=g+7+j
        yield from product_gate(t,g,-lifted(a),t)
        yield (-t,lifted(b),lifted(c))


SYMBOLS=[1]+[1<<v for v in range(1,7)]+[(1<<abs(a))^(a>0) for a,_,_ in CORE]
B=len(SYMBOLS)


def assigned(g,y):
    return {g+i for i,h in enumerate(SYMBOLS) if ((2*y+1)&h).bit_count()%2}


class Guarded:
    def __init__(self,r,widths):
        self.r=r
        self.widths=widths
        self.s=len(widths)
        assert self.s in (2,4,12)
        self.labels=list(range(self.s))
        self.pairs=[]
        self.slots=[]
        pos=4
        for size in widths:
            self.pairs.append([])
            self.slots.append([])
            for _ in range(r):
                self.pairs[-1].append((pos,pos+B))
                pos+=2*B
                self.slots[-1].append(range(pos,pos+size))
                pos+=size
        self.n=pos-1

    def spec(self,t):
        j=t if self.s==2 else min(t,self.s-1-t)
        return j//2+1,j%2

    def useful(self,x):
        return [j for j in self.labels if x>>(self.spec(j)[0]-1)&1==self.spec(j)[1]]

    def rows(self):
        yield from OLD
        for j in self.labels:
            name,b=self.spec(j)
            sense=name if b else -name
            for pair,slots in zip(self.pairs[j],self.slots[j],strict=True):
                for g in pair:
                    yield from group(g)
                    yield from ternary((-g,sense),self.n)
                for z in slots:
                    yield (-z,*pair)
                    yield from ternary((-z,sense),self.n)
            for k in range(j):
                for P in self.pairs[j]:
                    for Q in self.pairs[k]:
                        for g,h in product(P,Q):
                            yield from ternary((-g,-h),self.n)

    def bounds(self,q):
        m=3
        L=[(self.r-7*q)*w-q-m for w in self.widths]
        U=[self.r*(2*B+w) for w in self.widths]
        assert min(L)>=2 and 2*min(L)>max(U)
        assert all(l>u for l,u in zip(L[1:],U))
        assert sum(self.useful(0))==sum(self.useful(7))
        print("rank",q,"lower",L,"upper",U,flush=True)


def kernel(bits,assigned_mask,q):
    # Pivot columns for q simultaneous probes. Each entry encodes the
    # change as q affine functions of the same six-bit private string.
    cols={}
    changes=[]
    for j,pair in enumerate(bits):
        for k,g in enumerate(pair):
            h=0
            for l in range(q):
                c=0
                for i,v in enumerate(SYMBOLS):
                    if assigned_mask[g+i]>>l&1:
                        c^=v
                h|=c<<(7*l)
            changes.append(h)
            d=1<<(2*j+k)
            while h:
                key=h.bit_length()
                if key not in cols:
                    cols[key]=h,d,2*j+k
                    break
                v,w,_=cols[key]
                h^=v
                d^=w
    excluded={b//2 for _,_,b in cols.values()}
    assert len(excluded)<=7*q
    # Set every good pair to the same chosen nonzero value. Solve for
    # the pivots only, retaining the full four-pattern linear map.
    patterns=[]
    for choice in range(4):
        x=h=0
        for j,c in enumerate(changes):
            if j//2 not in excluded and choice>>(j%2)&1:
                x^=1<<j
                h^=c
        while h:
            v,w,_=cols[h.bit_length()]
            x^=w
            h^=v
        assert all(x>>(2*j)&3==choice for j in range(len(bits)) if j not in excluded)
        patterns.append(x)
    assert patterns[0]==0 and patterns[1]^patterns[2]==patterns[3]
    return excluded,patterns


def vector(p,x,j,mask,q,rng):
    excluded,patterns=kernel(p.pairs[j],mask,q)
    # One sample from the dummy kernel. Also verify its exact dimension.
    slots=[t for i,S in enumerate(p.slots[j]) if i not in excluded for t in S]
    pivots={}
    chosen=set()
    for t in slots:
        h=mask[t]
        dep={t}
        while h:
            i=h.bit_length()
            if i not in pivots:
                pivots[i]=h,dep
                break
            b,u=pivots[i]
            h^=b
            dep^=u
        else:
            if rng.randrange(2):
                chosen^=dep
    assert len(slots)-len(pivots)>=(p.r-7*q)*p.widths[j]-q
    assert chosen and not parity(mask,chosen)
    for code in patterns[1:]:
        y=rng.randrange(64)
        sample=set(chosen)
        for i,pair in enumerate(p.pairs[j]):
            for k,g in enumerate(pair):
                if code>>(2*i+k)&1:
                    sample.update(assigned(g,y))
        count=code.bit_count()*losses(CORE,y)
        assert not parity(mask,sample) and count>0
        yield sample,count


def parity(mask,one):
    out=0
    for j in one:
        out^=mask[j]
    return out


def verify(p,q,seed):
    p.bounds(q)
    rng=Random(seed)
    perm=list(range(1,p.n+1))
    rng.shuffle(perm)
    col=[0]+[v if rng.randrange(2) else -v for v in perm]
    public_mask=[0]+[rng.randrange(1<<q) for _ in perm]
    if q:
        # Force this test to exercise two different reached leaves.
        a,b,c=[abs(v) for v in col[1:4]]
        public_mask[c]=1^public_mask[a]^public_mask[b]
    mask=[public_mask[abs(v)] for v in col]
    words=[]
    expected=[]
    for x in (0,7):
        base={i+1 for i in range(3) if x>>i&1}
        words.append(base)
        expected.append(0)
        for j in p.useful(x):
            for delta,total in vector(p,x,j,mask,q,rng):
                words.append(base|delta)
                expected.append(total)

    full=(1<<len(words))-1
    readings=[0]*(p.n+1)
    for i,w in enumerate(words):
        for j in w:
            readings[abs(col[j])]|=1<<i
    for v in col:
        if v<0:
            readings[-v]^=full
    prefix=0
    for j,t in enumerate(readings):
        if public_mask[j]:
            prefix^=t
    mid=len(words)//2
    assert (prefix in (0,full)) if not q else prefix in ((1<<mid)-1,full^((1<<mid)-1))
    failures=[0]*len(words)
    counts=[0]*(p.n+1)
    total=0
    for c in p.rows():
        public=tuple(col[t] if t>0 else -col[-t] for t in c)
        if total%2:
            public=public[::-1]
        assert len(set(map(abs,public)))==3
        # The public frequency test uses only the signed positions.
        for t in public:
            counts[abs(t)]+=1
        a,b,d=public
        val=lambda t:readings[abs(t)]^(full if t<0 else 0)
        errors=full^(val(a)|val(b)|val(d))
        while errors:
            i=errors&-errors
            failures[i.bit_length()-1]+=1
            errors^=i
        total+=1
    assert failures==expected
    bit=max(range(1,p.n+1),key=counts.__getitem__)
    assert (readings[bit]^(readings[bit]>>mid))&1
    print("signed",q,p.n,total,len(words),"address",bit,counts[bit],
          "control losses",min(failures[1:mid]),max(failures),flush=True)


def one_way():
    """Without reversed sizes a genuine leaf action moves the first word."""
    p=Guarded(1,[123,181])
    L=[s-3 for s in p.widths]
    U=[s+2*B for s in p.widths]
    assert L[1]>U[0] and 2*L[0]>U[1]
    F=list(p.rows())
    assert ok(F,0) and ok(F,7)
    a=p.pairs[0][0][0]
    b=p.pairs[1][0][0]
    span=U[0]
    assert b-a==span
    def perm(j):
        if j<=3:
            return -j
        if a<=j<b:
            return j+span
        if b<=j<b+span:
            return j-span
        return j
    def act(w):
        return sum((((w>>(abs(perm(j))-1))&1)^(perm(j)<0))<<(j-1)
                   for j in range(1,p.n+1))
    def raw(c):
        return tuple((1 if j>0 else -1)*perm(abs(j)) for j in c)
    def restricted(rows,pins):
        def lit(v):
            return pins[abs(v)]^(v<0)
        return {frozenset(x for x in c if abs(x) not in pins) for c in rows
                if not any(abs(x) in pins and lit(x) for x in c)}
    # At 000 every position of the larger group is forced to zero.
    pins=dict.fromkeys([1,2,3,*range(b,p.n+1)],0)
    assert {perm(abs(perm(j))) for j in range(4,p.n+1)}==set(range(4,p.n+1))
    assert all(perm(perm(j))==j for j in range(4,p.n+1))
    assert restricted(F,pins)==restricted(map(raw,F),pins)
    assert act(0)==7 and act(7)==0
    # At 111 an unpaired position in an enabled large group would be lost.
    witness={1,2,3,b+span}|assigned(b,13)
    w=sum(1<<(i-1) for i in witness)
    k=losses(CORE,13)
    assert losses(F,w)==k and losses(F,act(w))>k
    print("one-way",p.n,len(F),L,U,k,losses(F,act(w)))


if __name__=="__main__":
    core()
    one_way()
    verify(Guarded(1,[58*(12+i) for i in range(1,13)]),0,9721)
    verify(Guarded(81,[484,589,704,830]),1,9722)
