"""Inactive z may be fixed on the diagonal and still act as a variable shift."""
from collections import Counter
from random import Random
from exact_normalized_diagonals_by_three_block_marginals import marginals, shift
from one_pair_of_signed_demand_matrices_for_every_formula_size import mux, pin
from reading_fixed_activation_headers_on_numbered_demands import condition, read


def fixed(q,c,balanced):
    rows = shift(q)
    pad = 2*q+2
    last = max(abs(v) for row in rows for v in row)
    # In shift(), 1 is the driver. Attach a fresh marker, live switch and value.
    names = {1:last+1,3:pad,4:pad+1,6:last+2,7:last+3,8:1}
    extra = pin(6,0,balanced)+pin(7,c,balanced)+mux(8,6,7)
    rows.extend(tuple((1 if v>0 else -1)*names[abs(v)] for v in r) for r in extra)

    def test(ds,cell):
        order = list(range(len(ds)))
        Random(123456+q+c).shuffle(order)
        event = ds[2*last+1]
        assert ds[1]==c
        data = [ds[j] for j in order]
        tags = []
        for passes in range(3):
            fs,t = condition(data,lambda i,j:cell(order[i],order[j]),event,passes=passes)
            h = Counter(fs)
            assert t>=2 and h[t]==h[t^1]==3
            tags.append(len(h))
            profile = Counter((v,h[k^1]) for k,v in h.items() if k>=2)
            if passes==0:
                assert profile[5,1]==(6 if q==3 else 0)
                assert profile[12,4]==(2 if q==5 else 0)
                assert not any(profile[k] for k in ((14,3),(24,6),(27,9)))
            elif q==3:
                assert profile[14,3]==3
            else:
                assert profile[24,6]==2*c and profile[27,9]==1-c
        assert tags==([40,10,10] if q==3 else [88,26+2*c,26+2*c])
        print("constant pair",q,c,balanced,len(rows),len(ds),tags)
    marginals(rows,serve=test)


if __name__=="__main__":
    assert read([],[],0,0) is None
    for q in (3,5):
        for c in (0,1):
            for balanced in (False,True):
                fixed(q,c,balanced)
