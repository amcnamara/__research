"""Parity coverage in hidden exclusive-choice blocks with a wrong final pin."""
from random import Random

from affine_switches_in_a_public_monomial_order import mix
from checking_the_readout_after_recovering_mixed_polar_families import (
    Field,Selector,acquire,calls,controls,encode,mixed,packet,probe)


def holes(k,pin=None,copies=1):
    """k+1 parity rows. The last right side is the final input z."""
    width=(k+1)*copies
    n=width*k+1
    F=[]
    for j in range(k):
        B=[1<<(width*j+i) for i in range(width)]
        F.extend({a|b for b in B[t+1:]} for t,a in enumerate(B[:-1]))
    z=1<<(n-1)
    for i in range(k+1):
        F.append({1<<(width*j+i*copies+t) for j in range(k)
                  for t in range(copies)}|{0 if i<k else z})
    if pin is not None:
        F.append({z,0} if pin else {z})
    return n,F


def fixture(k,pin,sign,copies=1):
    n,F=holes(k,pin,copies)
    H=mixed(n,F,37)
    rows,mark,primary=encode(n,[f.copy() for f in H],sign,14,with_primary=True)
    return n,F,H,rows,mark,primary,mix(n,Random(37))
