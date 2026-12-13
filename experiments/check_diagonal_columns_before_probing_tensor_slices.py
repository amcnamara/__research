"""Compare the literal projections and the binary masks at a true numbered entrance."""
from itertools import product
from random import Random

import numpy as np
from check_prescribed_cubic_moments_from_written_matrix_rows import (
    small_layout, rows_of, syndrome, cube,
)
from diagonal_columns_and_zero_products_in_one_numbered_layout import read, tests, extract
from read_one_integer_from_numbered_syndrome_rows import layouts
from shuffled_diagonal_supports_of_shared_demands import read as full


def literal():
    rng = Random(205700)
    n = 0
    for miss in product(range(2),repeat=3):
        labels = list(range(13))
        rng.shuffle(labels)
        columns = [0]*13
        zeros = []
        live = [v for v in product(range(2),repeat=3) if v!=miss]
        for b,(v,r) in enumerate(zip(live,labels[6:])):
            columns[r] = 1<<(b+1) if b<6 else 127
            for i,z in enumerate(v):
                columns[labels[2*i+z]] ^= columns[r]
                zeros.append((r,labels[2*i+1-z]))
        # Zero products are the only extra constraints after projection.
        for records in (zeros,[]):
            tables = tests(columns,records,0,0)
            for side in product(range(2),repeat=3):
                ids = [labels[2*i+j] for i,j in enumerate(side)]
                order = sorted(range(3),key=ids.__getitem__)
                s = tuple(ids[i] for i in order)
                v = tuple(int(miss[i]==side[i]) for i in order)
                assert set(tables[s])==set(product(range(2),repeat=3))-({v} if records else set())
                n += 1
    print("all corner reorientations, with and without conflicts",n)


def raw():
    m,_ = small_layout()
    rows = rows_of(m)
    order = np.arange(m.size)
    assert (m.marker,m.fixed)==(1152,8311)
    order[0],order[m.marker] = m.marker,0
    rows = order[rows]
    for u in range(4):
        receipts = []
        for toggle in range(2):
            word = np.frombuffer(m.lift(cube(2,u)),dtype=np.uint8)[order]
            word[0] ^= toggle
            rhs = syndrome(rows,word)
            assert word.sum()<=m.t
            (key,(t,f)), = layouts(rows,rhs,0,m.t)
            assert key==("miniature",)
            a,z = extract(t)
            assert a==[u&1,u>>1] and not z and f==2
            assert read(rows,rhs,0,m.t,{}) is None
            # A single additional constant separates the two possible signs.
            c = t[0,0,1]^f
            assert c==t[0,1,1]^f and c==toggle
            pin = c^(a[0]&a[1])
            assert pin==word[0]==full(rows,rhs,0,m.t,{})
            receipts.append(((a,z,f),int(word.sum()),c,pin))
        assert receipts[0][0]==receipts[1][0] and receipts[0][-1]!=receipts[1][-1]
        print("one matrix",len(rows),m.t,"same observations",receipts)


if __name__=="__main__":
    literal()
    raw()
