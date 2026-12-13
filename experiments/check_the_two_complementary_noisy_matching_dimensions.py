"""Check both uniform reductions on finite populations, treating every
other orientation or every false learner call as potentially untrustworthy.
"""
from collections import Counter
from itertools import product

from check_noisy_examples_on_address_spans_and_private_embeddings import (
    actual, finite_mle, fits, parity, population, projected_cell,
)
from noisy_parity_file_for_exact_affine_matching_counts import measured_label


def sign_from_plane(k, observations):
    """At a nonzero restricted support, at least one chosen bit is a label."""
    signs = set()
    if not k:
        return int(1 not in observations)
    for j,d in product(range(k),range(2)):
        labels = [measured_label(x,j,d) for x in observations]
        s = finite_mle(k-1,labels)
        a = (s&((1<<j)-1)) | (1<<j) | ((s>>j)<<(j+1))
        score = sum(1-2*parity(x,a) for x in observations)
        if 6*abs(score)>len(observations):
            signs.add(int(score<0))
    assert len(signs)<=1
    return next(iter(signs),None)


def plane_check(m):
    good=missed=0
    for a in range(1,1<<m):
        if a.bit_count()*2<m:
            continue
        for k,d in product(range(m+1),range(2)):
            guesses=set()
            for first in range(m-k+1):
                if k==0:
                    obs=[0]+[1]*(1-d)  # Uncollapsed guard.
                else:
                    obs=[0]  # One default with guard erased.
                    for x in range(1<<k):
                        w=actual([x<<first],a,d)
                        obs += [x]*w
                bit=sign_from_plane(k,obs)
                if bit is not None:
                    assert bit==d
                    good+=1
                    guesses.add(bit)
                else:
                    assert k>0 and ((a>>first)&((1<<k)-1))==0
                    missed+=1
            assert guesses=={d}
    return good,missed


def compiler_check(m):
    # Hide an r-bit word in m noisy inputs. The caller reads one live cell
    # per unknown bit, pinning r coordinates and splitting on the known tail.
    seen=failed=both=0
    for r in range(1,m+1):
        for secret in range(1<<r):
            test=population(r,secret)
            out=[]
            for offset in (0,(1<<m)-1):
                a=secret^offset
                if a.bit_count()*2<m:
                    # Even an adversarial answer on this input cannot fool validation.
                    out.append(secret^1)
                    failed+=1
                    continue
                data=[(x | (tail<<r), b^parity(offset,x|(tail<<r)))
                      for x,b in test for tail in range(1<<(m-r))]
                # Mixture of data computed using ordinary measured examples.
                assert Counter(data)==Counter(population(m,a))
                mask=offset&~((1<<r)-1)
                pins=tuple((1<<j,0) for j in range(r))+((mask,0),)
                n=1<<(m-r-int(bool(mask)))
                candidate=0
                for j in range(r):
                    value=projected_cell(m,pins,1<<j,[(data,data)],finite_mle)
                    assert value in (n-1,2*n-1)
                    candidate |= (int(value==n-1)^((offset>>j)&1))<<j
                    seen+=1
                out.append(candidate)
            assert {x for x in out if fits(x,test)}=={secret}
            both+=out[0]==out[1]
    return seen,failed,both


if __name__=="__main__":
    for m in (3,4,5,6):
        print("Width, sign planes (nonzero including endpoints, uniform),",
              "compiler (queries, hostile outputs, tied orientations)",
              m,plane_check(m),compiler_check(m),flush=True)
