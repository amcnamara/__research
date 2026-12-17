"""Direct finite checks for the interpolation and the weighted genuine score."""

from collections import Counter
from fractions import Fraction as F
from math import comb,perm

from calibrating_the_parity_on_all_balanced_public_masks import radial,sign,primitive


def kernel(L,j,size,x):
    return F(perm(size,j)*sum((-1)**n * comb(x,n)*comb(size-x,j-n)
                              for n in range(j+1)),L**j*max(1,comb(size,j)))


def heights():
    tests = 0
    for L in range(4,34):
        for a in range(1,L//4+1):
            for x in range(0,L//2+1,a):
                for t in range(a):
                    if x+t>L//2:
                        continue
                    survival = [F(perm(t,p),perm(2*a,p)) for p in range(t+2)]
                    mass = [s-u for s,u in zip(survival,survival[1:])]
                    assert sum(mass)==1 and min(mass)>=0
                    assert all(2*u<=s for s,u in zip(survival,survival[1:]))
                    for j in range(11):
                        v = 0
                        mixture = 0
                        for p,prob in enumerate(mass):
                            if p<=j:
                                v += (comb(j,p)*F(-2,L)**p*perm(2*a,p)
                                      *kernel(L,j-p,L-p,x))
                            mixture += prob*v
                        assert mixture==kernel(L,j,L,x+t)
                        tests += 1
    print("height checks",tests,flush=True)


def check_projection(v,k):
    base = set(v)
    assert len(base)==8 and all(x^y not in base for x in base for y in base)
    periods = [a for a in range(32) if all(v[i]==v[i^a] for i in range(32))]
    answers = [a for a in range(1,32) if all(sign(a,x)==1 for x in periods)]
    receipts = Counter()
    for a in answers:
        active = set(v[i] for i in range(32) if sign(a,i^k)==1)
        assert len(active)==4
        for selected in [active,base-active]:
            R,norm,corr = radial(len(selected),1)
            target = corr/norm
            raw = [F(0)]*256
            for mask in range(256):
                if mask.bit_count()==4:
                    s = sum(sign(mask,x) for x in selected)
                    raw[mask] = (R-s)**2/(70*norm)
            error = {x:sum(q*sign(mask,x) for mask,q in enumerate(raw))
                       -target*int(x in selected) for x in base}
            energy = sum(t*t for t in error.values())
            mass = sum(raw)
            assert mass<=2 and energy<=1
            weights = primitive([q+(1-sum(t*sign(mask,x) for x,t in error.items())/2)**2/256
                                 for mask,q in enumerate(raw)])
            size = 1<<(sum(weights)-1).bit_length()
            # A fair independent parity is used on every overflow.
            def excess(x):
                return -F(sum(q*sign(mask,x) for mask,q in enumerate(weights)),2*size)
            e = excess(next(iter(selected)))
            assert e>0 and all(excess(x)==(e if x in selected else 0) for x in base)
            assert sum(excess(x) for x in v)==16*e
            assert excess(v[k])==(e if selected==active else 0)
            receipts[(mass,energy,e)] += 1
    excesses = {t for _,_,t in receipts}
    assert excesses=={F(1225,16384)} and sum(receipts.values())==14
    print("mask laws",sum(receipts.values()),"excess",excesses,"energy",
          max(u for _,u,_ in receipts),flush=True)


if __name__=="__main__":
    heights()
    # The same eight changes before shuffling the names.
    from checking_eight_equal_gains_on_the_signed_public_diagonal import X,H,chord,high
    check_projection([chord(high(H,X[i&7])) for i in range(32)],0)
