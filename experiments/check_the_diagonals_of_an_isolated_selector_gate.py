"""The finite restriction used to determine every fixed or live output."""
from itertools import product

from exact_normalized_diagonals_by_three_block_marginals import marginals
from one_pair_of_signed_demand_matrices_for_every_formula_size import mux, pin


def check(live,c,balanced):
    rows = [tuple(-(i+3) if b else i+3 for i,b in enumerate(bits))
            for bits in product(range(2),repeat=3) if any(bits)]
    rows.extend([(-1,2,3),(1,-2,3)])
    rows.extend(pin(6,live,balanced))
    rows.extend(pin(7,c,balanced))
    rows.extend(mux(8,6,7))
    ds = marginals(rows)
    m = ds[1]
    assert m>=2 and set(ds)=={0,1,m,m^1}
    for beta in (0,1):
        z = 1-beta if live else c
        word = [None,beta,beta,0,0,0,live,c,z]
        expected = [v^b for v in word[1:] for b in (1,0)]
        for row in rows:
            names = sorted(map(abs,row))
            for values in product((0,1),repeat=3):
                r = dict(zip(names,values,strict=True))
                if any(r[abs(t)]==(t>0) for t in row):
                    expected.append(int(all(word[j]==r[j] for j in names)))
        actual = [v if v<2 else v^m^beta for v in ds]
        assert actual==expected
    print("selector",live,c,balanced,len(ds),ds.count(m),ds.count(m^1))


if __name__=="__main__":
    for l,c,b in product((0,1),repeat=3):
        check(l,c,b)
