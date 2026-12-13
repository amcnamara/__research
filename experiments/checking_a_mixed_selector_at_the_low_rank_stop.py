"""Selector powers invisible to exact zeroing at constant miss density.

Exercises the actual binary scalar rows on a 24-label restriction, without
building an order-twenty line table. The growing printed case is analytical.
"""

from fractions import Fraction as F
from itertools import combinations, product

from near_uniform_protected_syndromes_by_affine_sampling import Field
from sparse_public_pivots_for_a_first_verified_prism_pair import _pivots
from stopping_at_a_small_rank_on_missed_prism_chains import CASES, order_rank


def decompose(rank, moment):
    """The full Boolean interpolation at binary column rank r.

    Input is the multilinear moment oracle on r-1 variables with the
    remaining places filled by total. Recover all weights simultaneously.
    """
    weights = [moment(s) for s in range(1<<(rank-1))]
    for j in range(rank-1):
        for i in range(len(weights)):
            if not (i>>j)&1:
                weights[i] ^= weights[i^(1<<j)]
    return tuple(i for i,x in enumerate(weights) if x)


def all_weights():
    # All supports on an affine three-cube, with an optional forbidden pair.
    # Two free forms remain for the conflict test. Every coordinate is tested.
    ok = bad = 0
    for mask in range(256):
        support = tuple(x for x in range(8) if (mask>>x)&1)

        def moments(t):
            return sum((x&t)==t for x in support)%2

        assert decompose(4,moments)==support
        for i,j in combinations((1,2,4),2):
            for left,right in product((0,1),repeat=2):
                def vanish(t):
                    # (bit_i == left)(bit_j == right) times monomial t
                    return (moments(t|i|j)^((1-left)*moments(t|j))
                            ^((1-right)*moments(t|i))
                            ^((1-left)*(1-right)*moments(t)))==0
                wanted = not any(bool(x&i)==left and bool(x&j)==right for x in support)
                found = all(vanish(t) for t in range(8))
                assert found==wanted
                ok += int(found)
                bad += int(not found)
    print("Boolean supports, conflict passes and rejections",256,ok,bad)


def masks_and_slots():
    # Any nonzero field symbol has a nonzero projection onto a removed
    # final mask. Check the mask span on the first eligible field width.
    for den,eps,cut,_ in CASES:
        h = 17 if den==F(1,4) else 26
        m = h+(h%2)
        rows = [1<<j for j in range(h)] + [1|(1<<j) for j in range(h,m)]
        assert len(_pivots(rows))==m
        assert all((r&((1<<h)-1)).bit_count()==1 for r in rows)
        touched = F(13*649,2**19)
        assert touched<den
        # Deleting floor(eps/2 times all lines) active lines still leaves
        # an absolute deficit greater than eps/5 even as Q grows.
        lost = touched*F(h,2**h)+eps/4
        shortfall = (eps/2-F(1,2**(78*m)))*F(99,200)
        assert lost<eps and shortfall>eps/5
        assert eps/2<F(88,100000)
        assert 1-F(1,2**m)-F(h,2**h)-eps/2>den
        print("quarter or larger, cut, prefix bits, worst omission, deficit floor",
              den,cut,h,float(lost),float(shortfall))


def many_terms():
    # Twelve two-name blocks, at most one positive bit. Select the empty
    # set and every singleton. Diagonal XOR makes all twelve positive.
    labels = tuple(sum(1<<(2*i+(i==t)) for i in range(12)) for t in range(-1,12))
    assert len(_pivots(labels))==13>order_rank(20)
    diag = 0
    for v in labels:
        diag ^= v
    assert all((diag>>(2*i+1))&1 for i in range(12))
    # Contract one actual scalar slot. At field point X the bit masks are
    # literally the 24 coefficient bits on this projected label example.
    field = Field(1<<26)
    assert list(field.powers(2,24))==[1<<i for i in range(24)]
    histogram = [0]*14
    for mask in range(1<<13):
        # Low bit nominates the empty set. The next twelve bits nominate
        # singleton labels. Use the total and individual positive sites.
        h = (3 if mask&1 else 0)
        for i in range(12):
            if ((mask>>(i+1))^mask)&1:
                h ^= 1<<(2*i+1)
        form = field.form(2,h,24)
        got = sum(((v&form).bit_count()%2)<<j for j,v in enumerate(labels))
        assert got==mask
        terms = mask.bit_count()
        histogram[terms] += 1
        if 0<terms<=order_rank(19):
            # Use an actual chosen term as origin in its affine span.
            # A basis of terms always has a dual on the ambient labels.
            size = 1<<(terms-1)
            def moments(t):
                return (terms&1) if not t else int(t.bit_count()==1)
            assert decompose(terms,moments)==(0,)+tuple(1<<i for i in range(terms-1))
            assert size<=512
    print("scalar modulus, number, zero and small-rank children",
          field.modulus,sum(histogram),histogram[0],sum(histogram[1:11]))
    print("rank histogram at X",histogram)


if __name__=="__main__":
    all_weights()
    masks_and_slots()
    many_terms()
