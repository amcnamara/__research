"""Check the translated population and the price of losing the live zero."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from check_every_small_affine_pin_on_a_diluted_prism_cut import flats
from noisy_parity_file_for_exact_affine_matching_counts import (
    collapse, count_law, measured_label, normalize, padded_population, parity,
    query, reduce_pins, translate, translate_and_pin,
)


def equations(S,m):
    if not S:
        return ((0,1),)
    rows = [(a,parity(next(iter(S)),a)) for a in range(1,1<<m)
            if len({parity(x,a) for x in S})==1]
    return reduce_pins(m,rows)


def tv(a,b):
    return sum(abs(a.get(x,0)-b.get(x,0)) for x in a.keys()|b.keys())/2


def exact(n, secret):
    m=2*n
    a = secret | (((1<<n)-1)<<n)
    raw = list(padded_population(n,secret))
    stats = Counter()
    maxima = {}
    slices = [(s,equations(s,m)) for s in flats(m)]
    for v in range(1<<n):
        d=parity(a,v)
        true = Counter({1+2*x: 1+int(parity(x,a)==d)-int(x==0) for x in range(1<<m)})
        true[0]=1
        erased = Counter(translate(record,v) for record in raw if record[1]==0)
        assert erased==Counter(collapse(y) for y in true.elements())
        assert erased[0]==2-d
        for j in range(m):
            if a>>j&1:
                pairs = Counter(measured_label(x,j,d) for x in erased.elements())
                other,_ = measured_label(a,j,0)
                for u,b in product(range(1<<(m-1)),range(2)):
                    assert pairs[u,b]==1+(b==parity(u,other))
                    stats['inverse']+=1
        for S,rows in slices:
            for allow in (0,1):
                real = Counter({p:w for p,w in true.items() if w and
                                (allow if p==0 else p>>1 in S)})
                sample = Counter(translate_and_pin(z,v,S,allow) for z in raw)
                del sample[None]
                dist = tv(normalize(real),normalize(sample))
                if not S or d:
                    assert not dist
                if len(S)>=2:
                    assert sample.total()>=len(S)-1
                    assert dist<=F(1,len(S)-1)
                if S=={0} and not allow:
                    assert dist==1-d
                    stats['zero singleton']+=1
                maxima[len(S)]=max(maxima.get(len(S),0),dist)
                stats['sample']+=1
            bins = [count_law(m,a,d,S,l,0,None) for l in range(1<<m)]
            for l,expected in enumerate(bins):
                assert query(m,rows,v,raw,l,0,None)==expected
                stats['count']+=1
    print("Exact populations n, secret, checks, maximum conditional error by size",
          n,secret,stats,{s:str(maxima[s]) for s in sorted(maxima)},flush=True)


if __name__=="__main__":
    for n in (1,2):
        for secret in range(1<<n):
            exact(n,secret)
