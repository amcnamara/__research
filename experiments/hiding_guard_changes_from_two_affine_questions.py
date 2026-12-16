"""Which copies can change in unison after an adaptive parity prefix?"""
from itertools import combinations
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import relabel, rename
from adding_many_private_products_to_a_public_exchange import Copies
from choosing_an_address_by_conditional_clause_symmetries import apply, offer
from guarding_two_constant_words_with_four_literal_clauses import partitions
from recovering_a_witness_from_an_unsigned_public_duration import ok
from testing_public_exchange_directions_after_hidden_gates import source


def coordinates(one):
    """Represent each switch-on minus switch-off by its ANF coefficients.

    One constant, m labels x, n private bits y, and unordered private pairs.
    Compute the coefficients independently by evaluations. The general
    degree and separate-variable condition is proved in the branch note.
    """
    zero=one.track(0,0,0)
    def diff(x,y):
        return (one.track(x,y,1)^zero^x)>>one.m
    init=diff(0,0)
    left=[diff(1<<j,0)^init for j in range(one.m)]
    right=[diff(0,1<<i)^init for i in range(one.n)]
    pairs=[diff(0,(1<<i)|(1<<j))^init^right[i]^right[j]
           for i,j in combinations(range(one.n),2)]
    return [init,*left,*right,*pairs]


def columns(coeffs,width):
    return [sum((row>>j&1)<<i for i,row in enumerate(coeffs)) for j in range(width)]


def first_dependency(vectors):
    W={}
    for i,v in enumerate(vectors):
        use=1<<i
        while v:
            j=v.bit_length()
            if j not in W:
                W[j]=v,use
                break
            x,k=W[j]
            v ^= x
            use ^= k
        else:
            return use
    return 0


def public_coefficient(cols,shift,q,coeff):
    mask=sum(((q>>(abs(z)-1))&1)<<j for j,z in enumerate(cols[shift:shift+len(coeff)]))
    ans=0
    while mask:
        p=mask&-mask
        mask^=p
        ans^=coeff[p.bit_length()-1]
    return ans


def stagger(cols,p,coeff,questions,k):
    v=[sum(public_coefficient(cols,p.guard(b),q,coeff)<<(k*i)
           for i,q in enumerate(questions)) for b in range(p.r)]
    chosen=first_dependency(v)
    assert chosen
    return chosen


def wrong(F,w,n):
    data=w.to_bytes((n+7)//8,"little")
    def letter(v):
        j=abs(v)-1
        return (data[j//8]>>(j%8)&1)^(v<0)
    return sum(1 for a,b,c in F if not (letter(a) or letter(b) or letter(c)))


def code():
    m,F,W=source(1)
    n=8
    core=partitions(n,81)
    one=Copies(m,F,n,core,1)
    co=coordinates(one)
    k=len(co)
    eff=columns(co,one.width)
    assert k==60 and one.width==311
    assert not first_dependency(co)
    # Exact limit for synchronized substitution as a functional identity.
    independent=[]
    for a in eff:
        if not first_dependency([*independent,a]):
            independent.append(a)
    assert len(independent)==k
    assert not first_dependency(independent+[a<<k for a in independent])
    rng=Random(457)
    p=Copies(m,F,n,core,2*k+1)
    cols,R=rename(p.last,p.rows,rng)
    a,b=[relabel(p.track(x,0,0),cols) for x in W]
    assert ok(R,a) and ok(R,b)
    info={}
    j,terms=offer(p.last,R,info)
    assert (a^b)>>(j-1)&1
    assert apply(terms,a)==b and apply(terms,b)==a
    assert info["controls"]==p.r and info["slopes"]==22*p.r
    print(p.r,p.width,k,p.last,len(R),info,flush=True)
    # The first question splits the two real words. The second depends on
    # its actual answer. A third probe control at the end keeps them paired.
    d=a^b
    first=rng.getrandbits(p.last)
    if (first&d).bit_count()%2==0:
        first^=d&-d
    assert (first&d).bit_count()%2
    samples=[first,rng.getrandbits(p.last),rng.getrandbits(p.last)]
    kept=[h^((h&d).bit_count()%2)*(d&-d) for h in samples[1:]]
    def read(questions,x):
        return tuple((h&x).bit_count()%2 for h in questions)
    assert read(kept,a)==read(kept,b)
    for side,questions in enumerate(([first,samples[1]],[first,samples[2]],kept)):
        use=stagger(cols,p,eff,questions,k)
        tested=checks=0
        X=[*W,0,(1<<m)-1,rng.getrandbits(m)]
        for y in range(1<<n):
            v=one.track(0,y,0)
            delta=one.track(0,y,1)^v
            for x in X:
                direct=one.track(x,y,1)^one.track(x,y,0)
                trial=delta
                for i in range(m):
                    if x>>i&1:
                        trial ^= co[1+i]<<m
                assert trial==direct
                tested+=1
                if y in (0,81,255) and x in W and (side==2 or read([first],relabel(p.track(x,0,0),cols))[0]==side):
                    baseline=relabel(p.track(x,0,0),cols)
                    changed=relabel(p.track(x,y,use),cols)
                    assert read(questions,changed)==read(questions,baseline)
                    losses=wrong(R,changed,p.last)
                    assert losses==use.bit_count()*sum(not ok([c],y) for c in core)>0
                    checks+=1
        print("branch",side,"active",use.bit_count(),"delta",tested,"physical",checks,flush=True)


if __name__=="__main__":
    code()
