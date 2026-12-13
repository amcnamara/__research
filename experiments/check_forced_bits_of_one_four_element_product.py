"""Local check of PR-COMP and the field target uniqueness in product-readout.md."""
from collections import Counter
from itertools import product

from product_readout import moment_basis, moment_masks, parity
from semilinear_shift_grouping import linear
from terminal_pfaffian_minors import mul


def check():
    counts = Counter()
    for columns in product(range(4),repeat=4):
        table = [mul(z&3,z>>2)^linear(columns,z) for z in range(16)]
        fibers = [[z for z,q in enumerate(table) if q==t] for t in range(4)]
        assert all(len(s)%2==1 for s in fibers)
        retained = [moment_basis(moment_masks(4,1),s) for s in fibers]
        for h in range(1,16):
            hits = [{parity(h&z) for z in s} for s in fibers]
            assert hits==[{parity(h&z) for z in s} for s in retained]
            forced = [t for t,q in enumerate(hits) if len(q)==1]
            assert len(forced)<=1
            counts[len(forced)]+=1
    assert counts=={0:960,1:2880}
    print("PR-COMP on each single four-element site: counts by forced targets",counts)


if __name__=="__main__":
    check()
