"""Enumerate the self and cross estimates used by the hybrid.

A two-bit outside word, one or two modifiable coordinates and one
independently addressed common vertex. At a local flip even unrelated
multipliers on the two ends are allowed. On a tie there is one function.
"""
from fractions import Fraction
from itertools import product

from one_activation_body_for_all_hashes_and_parity_masks import parity


def signs(x):
    return tuple(1-2*(x>>j&1) for j in range(4))


def fw(f):
    return tuple(sum(v*(1-2*parity(i&j)) for j,v in enumerate(f)) for i in range(4))


def mask_table(b):
    # b denotes the support mask, not the number of coordinates.
    for i in range(16):
        g=signs(i)
        if all(g[j&b]==g[j] for j in range(4)):
            yield g


def trial(den,b):
    rho=Fraction(den-2,den)
    gains=[rho**j.bit_count() for j in range(4)]
    weights=[(den-1)**(2-j.bit_count()) for j in range(4)]
    terms=0
    g2={}
    lower={}
    edits={}
    for x in range(16):
        f=signs(x)
        coeff=fw(f)
        g2[x]=sum(gains[j&~b]*v*v for j,v in enumerate(coeff))
        edits[x]=[]
        for g in mask_table(b):
            h=tuple(v*y for v,y in zip(f,g))
            edits[x].append((h,fw(h)))
        for h,y in edits[x]:
            assert g2[x]==sum(gains[j&~b]*v*v for j,v in enumerate(y))
            assert rho**b.bit_count()*g2[x]<=sum(c*v*v for c,v in zip(gains,y))
        lower[x]=min(sum(g*v*v for g,v in zip(gains,y)) for _,y in edits[x])
    covered=negative=0
    worst=32
    for x,y in product(range(16),repeat=2):
        cross=[]
        for (f,u),(g,v) in product(edits[x],edits[y]):
            corr=sum(t*a*c for t,a,c in zip(gains,u,v))
            # Unnormalized Walsh transforms have denominator 4 in dimension two.
            direct=sum(f[i]*g[j]*weights[i^j] for i in range(4) for j in range(4))
            assert corr*den**2==4*direct
            assert -(g2[x]+g2[y])<=2*corr
            cross.append(corr)
            terms+=1
        point=((den-1)*(lower[x]+lower[y])+2*min(cross))/(32*den)
        budget=((den-1)*rho**b.bit_count()-1)*(g2[x]+g2[y])/(32*den)
        assert point>=budget
        covered+=int(point==budget)
        negative+=int(point<0)
        worst=min(point,worst)
    return terms,covered,negative,worst


def sharp():
    for den in [3,4,8,16]:
        for b in range(4):
            terms,ties,neg,worst=trial(den,b)
            d=b.bit_count()
            rho=Fraction(den-2,den)
            # The exposed gate states whether the first vertex changed.
            # If so read that diagonal. Otherwise use all d of the outside bits.
            goal=((den-1)*rho**d-1)/den
            literal=0
            for a,z in product(range(8),repeat=2):
                y=a^z
                def read(t):
                    return t&1 if z&1 else parity((t>>1)&b)
                literal+=(1-2*(read(a)^read(y)))*(den-1)**(3-z.bit_count())
            assert literal==8*den**3*goal
            assert ties and bool(neg)==(goal<0)
            if neg:
                assert worst==goal
            print(den,b,terms,ties,neg,goal)


if __name__=="__main__":
    sharp()
