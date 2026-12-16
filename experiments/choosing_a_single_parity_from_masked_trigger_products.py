"""One parity from the printed interactions of an anchored trigger set.

No input to the reader except proper signed clauses, arity and coins.
A supplied support of differing bits is only used in scoring the tests.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from random import Random

from a_common_parity_for_public_clause_resets import Indexed
from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel, shorten
from decoding_chart_sketches import vector_sum
from decoding_two_public_words_from_an_affine_space_of_odd_moments import basis
from recovering_a_witness_from_an_unsigned_public_duration import ok, support
from testing_public_exchange_directions_after_hidden_gates import unique


def bit(t):
    return 1<<(abs(t)-1)


def parity(a):
    return a.bit_count()&1


def signs(k):
    return [v for v in range(1<<k) if parity(v)]


def source(k,active,edges=True,*,omit=frozenset()):
    """One private nonconstant word. No switch position.
    A new product replaces a use of one of the ternary implications.
    """
    V=signs(k)
    m=len(V)
    copies=(m+8)//8
    n=copies*8
    pad=n
    assert n>m
    F=[tuple(v+(8*i if v>0 else -8*i) for v in row)
       for i in range(copies) for row in unique()]
    x=sum(85<<(8*i) for i in range(copies))
    tags=list(range(n+1,n+m+1))
    e=[(i+1) if ((x^active)>>i&1)==0 else -i-1 for i in range(m)]
    y=x|active<<n
    def binary(a,b):
        F.extend([(a,b,pad),(a,b,-pad)])
    prods={}
    for i,t in enumerate(tags):
        binary(-t,e[i])
    for i,s in enumerate(tags):
        for j,t in enumerate(tags):
            if i==j:
                continue
            if edges and parity(V[i]&V[j]) and (min(i,j),max(i,j)) not in omit:
                p=n+m+1+len(prods)
                prods[i,j]=p
                binary(-p,s)
                binary(-p,e[j])
                binary(-p,t)
                F.append((p,-s,-e[j]))
                if active>>i&1 and active>>j&1:
                    y|=bit(p)
            else:
                F.append((-s,-e[j],t))
    N=n+m+len(prods)
    assert all(len(set(map(abs,row)))==len(row)==3 for row in F)
    assert ok(F,x) and ok(F,y)
    return N,F,(x,y),tags,prods


def certified(idx,pins):
    """All off is an autarky, obtained from these pins."""
    a=idx.closure({-s for s in pins})
    if not a:
        return None
    for t in a:
        if any(a.isdisjoint(c) for c in idx.at[-t]):
            return None
    return sum(bit(t) for t in a)


def conjunction(idx,a,b,c):
    """Accept a signed proxy for ab only if all four cases pass."""
    for x in (0,1):
        for y in (0,1):
            trial=idx.closure({a if x else -a,b if y else -b})
            if trial is not None and (c if x and y else -c) not in trial:
                return False
    return True


def inspect(F):
    """Predict the trigger positions and the usable product graph."""
    counts=Counter(v for c in F if len(c)==2 for v in c)
    pins=sorted((a for a in counts if counts[a]>1 and counts[-a]==1),key=abs)
    if not pins:
        # When no products were printed, read incoming tags from
        # the opposite pairs of the original ternary implications.
        trial=set()
        for c in F:
            if len(c)==3:
                for i,v in enumerate(c):
                    if tuple(-u for j,u in enumerate(c) if i!=j) in F:
                        trial.add(-v)
        pins=sorted(trial,key=abs)
    if not pins or len(pins)!=len(set(map(abs,pins))):
        return
    idx=Indexed(F)
    cleared=certified(idx,pins)
    if not cleared:
        return
    ids={t:j for j,t in enumerate(pins)}
    pinset=set(map(abs,pins))
    near=defaultdict(set)
    for c in F:
        if len(c)==2:
            for a,b in (c,c[::-1]):
                if a in ids and cleared&bit(b) and abs(b) not in pinset:
                    near[-b].add(ids[a])
    rows=[1<<i for i in range(len(pins))]
    products={}
    for c,U in near.items():
        for i,j in combinations(sorted(U),2):
            if (i,j) not in products and conjunction(idx,pins[i],pins[j],c):
                products[i,j]=c
                rows[i]|=1<<j
                rows[j]|=1<<i
    return Reader(pins,cleared,rows,products)


@dataclass
class Reader:
    pins: list
    cleared: int
    rows: list
    products: dict

    def __post_init__(self):
        self.bits=[bit(t) for t in self.pins]
        self.pivots=tuple(basis(self.rows))

    def transpose(self,u):
        return vector_sum(self.rows[i] for i in support(u))

    def mask(self,u,s,t,fair):
        # s is the parities of the failure indicators to add.
        # t indexes a parity of the pivot outputs, with zero replaced.
        if not t:
            return fair
        a=fair&~self.cleared
        v=sum(1<<self.pivots[j] for j in support(t))
        coeff=s^(s&u)^(u&self.transpose(v))
        a^=vector_sum(self.bits[i] for i in support(coeff))
        for (i,j),p in self.products.items():
            if ((s>>i&u>>j)^(s>>j&u>>i))&1:
                a^=bit(p)
        return a

    def choose(self,n,bits):
        m=len(self.rows)
        return self.mask(bits(m),bits(m),bits(len(self.pivots)),bits(n))


def choose(n,rows,bits):
    F=set.union(*shorten(rows))
    R=inspect(F)
    return R.choose(n,bits) if R else bits(n)


def trial(k,active,edges,rng):
    n,F,(x,y),pins,products=source(k,active,edges)
    cols,rows=rename(n,F,rng)
    a=choose(n,rows,rng.getrandbits)
    R=inspect(set.union(*shorten(rows)))
    X,Y=(relabel(v,cols) for v in (x,y))
    assert ok(rows,X) and ok(rows,Y)
    assert R is not None
    assert set(R.pins)=={cols[v] for v in pins}
    assert set(map(abs,R.products.values()))<={abs(cols[v]) for v in products.values()}
    assert len(R.products)*2==len(products)
    assert len(R.pivots)==(k if edges else len(pins))
    assert not (X^Y)&~R.cleared
    S=sum(1<<i for i,v in enumerate(R.bits) if (X^Y)&v)
    assert bool(S)==bool(active)
    if not S:
        return
    A=len(basis([R.rows[i]&S for i in support(S)]))
    return R,X^Y,S,A,n,len(F),parity(a&(X^Y))


if __name__=="__main__":
    rng=Random(6186)
    for k in range(3,7):
        for edges in (False,True):
            active=rng.randrange(1,1<<len(signs(k)))
            R,D,S,A,n,L,c=trial(k,active,edges,rng)
            print("received",k,edges,len(R.pins),len(R.pivots),A,n,L,c,flush=True)
