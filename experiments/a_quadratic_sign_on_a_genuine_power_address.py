"""Signed test of a binary quadratic response with linear-size amplification.

The score is computed on the reduction side. It does not receive the old
word, the genuine address or endpoints. Small direct counts verify all
masks, including those on which the sum vanishes.
"""
from collections import Counter
from functools import reduce
from fractions import Fraction
from itertools import product
from operator import xor
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    X, Alphabet, circuit, rename, relabel, satisfied, parity,
)
from an_excluded_address_on_one_signed_literal import Printed, printed


def sign(v):
    return 1-2*(v&1)


def hadamard(a):
    step = 1
    while step<len(a):
        for i in range(0,len(a),2*step):
            for j in range(i,i+step):
                h,l = a[j],a[j+step]
                a[j],a[j+step] = h+l,h-l
        step *= 2
    return a


def law(pin, verbose=True):
    """One forced binary choice over the eight-element field.

    pin is the signed unary condition in the formula. The production
    proposal uses graphs of choices. The test is the one-node case.
    """
    field = Alphabet(3)
    q = field.q
    F = range(q)
    mult = field.mul
    def trace(a):
        b = mult(a,a)
        return a^b^mult(b,b)
    pairing = [sum(trace(mult(u,1<<i))<<i for i in range(3)) for u in F]
    assert sorted(pairing)==list(F)
    def index(masks,p):
        return sum(pairing[z]<<(3*i) for i,z in enumerate(masks))+(p<<15)

    # Brute force every latent tuple and all auxiliary violations.
    size = q**4
    out = [0]*(2*q**5)
    for a,b,c,d in product(F,repeat=4):
        f,g = mult(a,b),mult(c,d)
        violation = (mult(f,a)^a,mult(g,c)^c,1^f^g,
                     mult(a,c),a if pin else c)
        y = trace(g)
        out[sum(t<<(3*i) for i,t in enumerate(violation))+(y<<15)] += 1
    assert out[pin<<15]==q*(q-1) and out[(1-pin)<<15]==0
    moment = Fraction(sum(t*t for t in out),size)
    hadamard(out)
    total = Counter()
    # Independent calculation by exact summation on the two private ports.
    roots = {(u,v):[t for t in F if mult(u,mult(t,t))==mult(v,t)]
             for u,v in product(F,repeat=2)}
    for u,w,v,e,l in product(F,repeat=5):
        for p in range(2):
            z = sum(sign(trace(v^mult(u,a)^mult(w,c)^mult(e,mult(a,c))
                               ^mult(l,a if pin else c)))
                    for a in roots[u,v] for c in roots[w,v^p])
            assert z*q*q==out[index((u,w,v,e,l),p)]
            total[p,z] += 1
    assert sum(total.values())==2*q**5
    assert moment==Fraction(sum(z*z*n for (p,z),n in total.items()),2*q**5)
    assert moment>=(Fraction(2*q-1,q))**2
    vals = []
    for p in range(2):
        raw = Fraction(sum(z*n for (j,z),n in total.items() if j==p),q**5)
        assert raw*sign(p*pin)==Fraction(q-1,q)
        clipped = Fraction(sum(((z>0)-(z<0))*n for (j,z),n in total.items() if j==p),q**5)
        survival = 1-Fraction(total[p,0],q**5)
        vals.append((clipped,survival))
    if verbose:
        print("pin, second moment, (clipped,nonzero) by p",pin,moment,vals)
    return vals


def compare():
    return {pin:law(pin) for pin in range(2)}


def exact(pins,P,stats):
    """Independent samples, final sign, fair on a vanishing product."""
    a = Fraction(sign(P))
    nz = Fraction(1)
    for i,pin in enumerate(pins):
        b,s = stats[pin][P>>(i+1)&1]
        a *= b
        nz *= s
    return a,nz


def masked(p,tag,mask,desired):
    """Full physical linear bit with specified value on the selected change."""
    if parity(mask&tag)!=desired:
        mask ^= tag&-tag
    return p.physical(mask)


def physical(stats):
    # Reduced print from d12b801ce. Use the source and affine masks
    # from the generator to score a public prediction. No true word
    # goes into the prediction or the conditional parity construction.
    from reading_a_free_suffix_after_the_hidden_odd_powers import (
        B, PAD, ternary
    )
    seed = 400
    F,true = circuit(seed)
    n,C = F.full()
    perm,Q = rename(n,C,Random(847))
    del C
    p = printed(n,Q)
    assert isinstance(p,Printed)
    a,b = (relabel(w,perm) for w in F.pair(true))
    assert satisfied(Q,a,b)
    # Signed unary old clauses, read in the generator's physical chart.
    # The complete four rows rather than a hidden bit determine each pin.
    start = 9+B
    columns = {abs(perm[j]):(j if perm[j]>0 else -j)
               for j in (1,2,3,*range(start,start+4))}
    clauses = {tuple(sorted((columns[abs(t)] if t>0 else -columns[-t] for t in c),
                            key=abs))
               for c in Q if all(abs(t) in columns for t in c)}
    del Q
    pins = []
    for j in range(start,start+4):
        values = [int(h>0) for h in (-j,j) if {tuple(sorted(c,key=abs)) for c in ternary((h,),PAD)}<=clauses]
        assert len(values)==1
        pins.append(values[0])
    rng = Random(504)
    P = [reduce(xor,(rng.randrange(32) for _ in range(5))) for _ in range(5)]
    assert P==[5,0,17,24,2]
    # Recover the generator's chart-to-group correspondence, including
    # a check that it is unchanged at every suffix value.
    images = []
    for x in X:
        tags = set()
        for y in range(4):
            raw = F.raw(x|(y<<6))
            steps = F.direct(raw,positions=True)
            c = sum(1<<(abs(perm[F.tags[i,i]])-1) for i in steps)
            tags.add(sum(parity(g&c)<<j for j,g in enumerate(p.groups)))
        assert len(tags)==1
        images.append(tags.pop())
    assert sorted(images)==list(p.vectors)
    actual = sum(parity(g&(a^b))<<j for j,g in enumerate(p.groups))
    index = images.index(actual)
    # Complete tally for the two answer signs, THEN compare to the verified pair.
    for i in (0,2):
        mean,nz = exact(pins,P[i],stats)
        cnt = Counter()
        for target,v in enumerate(images):
            for answer in (0,1):
                agree = (target>>i&1)==answer
                for mask in range(256):
                    cut = masked(p,v,mask,agree)
                    cnt[answer] += parity((a^b)&cut)
        assert cnt[index>>i&1]==1152 and cnt[1-(index>>i&1)]==896
        actual_score = sum(Fraction(count,2048)*(1+sign(t)*mean)/2
                           for t,count in cnt.items())
        # Averaging over uniform synthetic addresses, exactly half
        # of the eight targets agree with either possible forecast.
        assert actual_score==Fraction(1,2)+sign(index>>i)*mean/16
        print("signed score",n,len(F.rows),i,actual,index,mean,nz,actual_score,
              "minus fake",actual_score-Fraction(1,2))


if __name__=="__main__":
    results = compare()
    for h in (1,4,16,64):
        mu,nu = exact([1]*h,(2<<h)-1,results)
        print(h,"clipped sign",float(abs(mu)),"any return",float(nu))
    physical(results)
