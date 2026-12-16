"""One public bit using only a local affine restriction of the source.

A trial sees n positions and all signed ternaries. It takes a proposed
source set, which for the growing layout is the first m names from n.
The checker supplies the true words only after constructing the cut.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random
from fractions import Fraction

from adding_a_local_correction_to_a_public_parity import Cut
from hidden_symmetric_words_on_a_public_noise_table import Alphabet, parity
from one_public_walk_for_all_constant_correction_sizes import (
    dim, pair_count, Protected, Schedule, satisfied,
)
from pinning_an_unsatisfied_prefix_before_choosing_the_public_parity import (
    propagate,
)
from square_root_gain_from_the_dummy_public_differences import (
    arity, chart, extract, make, packed, shape, square, weights,
)
from testing_unequal_private_dimensions_on_two_signed_words import (
    B, group,
)
from forced_public_choices_in_two_activation_halves import ternary


def impose(pivots, lhs, rhs):
    while lhs:
        j = lhs.bit_length()-1
        if j not in pivots:
            pivots[j] = lhs, rhs
            return
        a, b = pivots[j]
        lhs ^= a
        rhs ^= b
    if rhs:
        raise ValueError("empty affine relaxation")


def local_rows(H):
    bad = defaultdict(set)
    for clause in H:
        row = sorted(clause, key=abs)
        bad[tuple(abs(t) for t in row)].add(
            sum(int(t < 0)<<i for i, t in enumerate(row)))
    rows = {}
    for scope, forbidden in bad.items():
        allowed = set(range(8)) - forbidden
        if not allowed:
            raise ValueError("empty table")
        for a in range(1,8):
            signs = {parity(a & y) for y in allowed}
            if len(signs) == 1:
                u = sum(1 << (j-1) for i,j in enumerate(scope) if (a>>i)&1)
                impose(rows,u,signs.pop())
    return rows


def solve(rows,seed):
    """A uniform seed gives a uniform point of the affine relaxation."""
    for j in sorted(rows):
        a,b = rows[j]
        if parity(a & seed) != b:
            seed ^= 1 << j
    return seed


class Probes:
    def __init__(self,n,H,sites):
        self.n = n
        self.sites = tuple(sorted(set(sites)))
        self.body = []
        self.payload = []
        source = set(self.sites)
        for row in H:
            side = self.payload if all(abs(t) in source for t in row) else self.body
            side.append(row)
        self.rows = local_rows(self.payload)

    def probe(self,seed):
        x = solve(self.rows,seed)
        return propagate(self.n,self.body,
                         [t if x>>(t-1)&1 else -t for t in self.sites])

    def single(self,bits):
        u = self.probe(bits(self.n))
        a = bits(self.n)
        if u and not parity(a & u):
            a ^= u & -u
        return Cut(a,(),0)

    def combined(self,info,count,bits):
        if not info or not count:
            return Cut(bits(self.n),(),0)
        d,entry = info
        ids = extract(entry)
        events = Counter(packed(self.probe(bits(self.n)),ids) for _ in range(count))
        return make(self.n,ids,square(weights(d,events)),bits)


def choose(n,H,bits,count=1,sites=None):
    """The list of sources is optional, never a list of values."""
    if sites is None:
        k=2
        while 1<<k <= n:
            size = arity(*shape(k))
            if size == n:
                sites = range(1,(1<<k)+1)
                break
            if size > n:
                break
            k += 1
    if sites is None:
        return Cut(bits(n),(),0)
    try:
        sampler = Probes(n,H,sites)
    except ValueError:
        return Cut(bits(n),(),0)
    if count == 1:
        return sampler.single(bits)
    return sampler.combined(chart(n,H),count,bits)


def linear(mask,value):
    pos = [i+1 for i in range(mask.bit_length()) if mask>>i&1]
    for pattern in product([1,-1],repeat=len(pos)):
        if (pattern.count(-1) % 2) != value:
            yield tuple(a*b for a,b in zip(pos,pattern))


def guarded(s,q,x):
    """Four observed bits at consecutive multiples of B. Use q false guards."""
    rows=[]
    for i in range(s):
        g=1+i*B
        if i>=q:
            for j in range(B):
                y= g+j
                rows.extend(ternary((y if not j and (x>>i)&1 else -y,),s*B))
        else:
            for c in group(g):
                rows.append(tuple(-t if abs(t)==g and x>>i&1 else t for t in c))
    return rows


def lift(x,s):
    return sum(((x>>i)&1)<<(B*i) for i in range(s))


def pilot(seed=380):
    s=4
    field=Alphabet(s)
    modes=Schedule(field.q,[16,8,4,0])
    d=4
    width=dim(d)+2
    rng=Random(seed)
    count=d+1+modes.steps*pair_count(d)
    target=13
    while True:
        data=[[rng.randrange(field.q),rng.randrange(1,field.q)] for _ in range(count)]
        old=[rng.randrange(1<<(s+1)) for _ in range(s*width)]
        F=Protected(s,[],d,old,data,field,modes)
        v,w,_=F.direct(sum(((target>>i)&1)<<(i*width) for i in range(s)))
        if v!=w and 0 not in (sum(v),sum(w)):
            break
    products=Counter()
    for v in range(1<<s):
        u=sum(((v>>i)&1)<<(i*width) for i in range(s))
        x,y=F.pair(v,raw=u)
        products[x^y]+=1
    z=F.pair(target,raw=sum(((target>>i)&1)<<(i*width) for i in range(s)))
    assert products[z[0]^z[1]]==1
    for h in ('pins','mixed','extra',1,2,3,4):
        n = s if h in ('pins','mixed') else (s+int(h=='extra'))*B
        if h == 'mixed':
            # Each row contains three positions. The off-diagonal matrix
            # is nonsingular over the binary field in even dimension.
            H=[c for i in range(s) for c in linear(15^(1<<i),parity((15^(1<<i))&target))]
        elif h=='pins':
            H=[c for i in range(s) for c in ternary(((i+1 if target>>i&1 else -i-1),),s)]
        elif h=='extra':
            # One guard outside all four measured bits. Local rows leave
            # its 27-bit extension unconstrained.
            H=[c for i in range(s) for c in ternary((1+i*B if target>>i&1 else -1-i*B,),n)]
            H.extend(group(s*B+1))
            for j in range(1,n+1):
                if j<=s*B and (j-1)%B:
                    H.extend(ternary((-j,),n))
        else:
            H=guarded(s,h,target)
        true=target if n==s else lift(target,s)
        rows=[rng.randrange(1<<(n+1)) for _ in range(s*width)]
        for j in range(s):
            a=1<<((j if n==s else B*j)+1)
            for b in rows[width*j:width*j+width-1]:
                a ^= b
            rows[width*(j+1)-1]=a
        F=Protected(n,H,d,rows,data,field,modes)
        size,clauses=F.full()
        x,y=F.pair(true)
        assert satisfied(clauses,x,y) and x!=y
        clauses=[tuple(rng.sample(c,3)) for c in clauses]
        rng.shuffle(clauses)
        P=Probes(size,clauses,range(1,n+1))
        # For this projection and this input, count all fibers directly.
        active=[(j if n==s else B*j) for j in range(s)]
        def project(u):
            y=solve(P.rows,u)
            return sum(((y>>j)&1)<<i for i,j in enumerate(active))
        a=project(0)
        image={a}
        for j in range(n):
            v=project(1<<j)^a
            image |= {b^v for b in image}
        assert target in image and len(image)==(1 if isinstance(h,str) else 1<<h)
        trials=Counter()
        for entry in sorted(image):
            fake=entry if n==s else lift(entry,s)
            assert project(fake)==entry
            v=P.probe(fake)
            t,u=F.pair(solve(P.rows,fake))
            assert v==t^u
            trials[v]+=1
        assert trials[x^y]==1
        cut=choose(size,clauses,rng.getrandbits,sites=range(1,n+1))
        assert not cut.nonlinear and (cut(x)^cut(y))==parity(cut.linear&(x^y))
        if isinstance(h,str):
            assert cut(x)^cut(y)
        if h=='extra':
            assert len(P.rows)==n-B
            wrong = true ^ (1<<(s*B+1))
            assert solve(P.rows,wrong)==wrong
            assert P.probe(wrong)==x^y
            assert not satisfied(clauses,*F.pair(wrong))
            cut=choose(size,clauses,rng.getrandbits,2,sites=range(1,n+1))
            assert cut(x)^cut(y)==parity(cut.linear&(x^y))
        print(h,n,size,len(clauses),len(P.rows),len(image),trials[0],
              Fraction(trials[x^y],2*len(image)),flush=True)


if __name__=='__main__':
    pilot()
