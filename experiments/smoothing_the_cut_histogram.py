"""Exact signed energy spectra, then convolution with independent path cuts."""

from fractions import Fraction
from itertools import product
from math import comb, exp, sqrt


def check(n, edges, d, K):
    m = len(edges)
    signed = [0]*(m+1)
    for s in product((-1,1),repeat=n):
        k=sum(s[i]!=s[j] for i,j in edges)
        signed[k]+=s[0]*s[-1]
    assert all(sum(x*(2*k-m)**j for k,x in enumerate(signed))==0 for j in range(d))
    coeffs = [sum(w*comb(K,j-k) for k,w in enumerate(signed) if 0<=j-k<=K)
              for j in range(K+m+1)]
    tv = Fraction(sum(map(abs,coeffs)),2**(K+n))
    upper = sqrt(m+K+1)*(exp(1)*m*m/(K*d))**(d/2)
    assert tv <= upper
    # The histogram has lost total variation, but binomial smoothing preserves exponential tilt.
    assert sum(w*2**j for j,w in enumerate(coeffs))==3**K*sum(w*2**k for k,w in enumerate(signed))
    return int(upper<1)


if __name__=='__main__':
    good=0
    for n in range(4,10):
        e=[(i,i+1) for i in range(n-1)]
        for K in (16,64,256):
            good+=check(n,e,n-1,K)
    assert good>=10
    print(f"18 exact convolved histograms and tilted masses; {good} nontrivial analytic TV bounds.")
