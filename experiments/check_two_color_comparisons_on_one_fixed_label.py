"""Eliminate the actual degree-three block tables with two aliased fixed shifts."""
from collections import Counter

from exact_normalized_diagonals_by_three_block_marginals import marginals, shift


def alias(q,a,b):
    raw = shift(q,0)
    # Retain one pin and the common seven-clause pad. Give edge two fresh
    # color labels and fresh ladder variables, even though the pad is reused.
    rows = list(raw[-8:])
    pad = set(range(2*q+2,2*q+5))
    last = max(abs(t) for row in raw for t in row)
    for k,value in enumerate((a,b)):
        def name(i):
            if i==1:
                return -1 if value else 1
            if not k or i in pad:
                return i
            return i+last-1-3*int(i>max(pad))
        rows.extend(tuple((1 if x>0 else -1)*name(abs(x)) for x in row) for row in raw[:-8])
    forms = marginals(rows)
    h = Counter(forms)
    both = Counter((n,h[x^1]) for x,n in h.items() if x>=2)
    assert forms[1]==0
    if q==3:
        assert len(forms)==284 and len(h)==14 and both[14,3]==6
    else:
        assert len(forms)==940 and len(h)==46+2*(a+b)
        assert both[24,6]==2*(a+b) and both[27,9]==2-a-b
    print("alias",q,a,b,len(forms),len(h),both)


if __name__=="__main__":
    for q in (3,5):
        for a,b in ((0,0),(1,0),(1,1)):
            alias(q,a,b)
