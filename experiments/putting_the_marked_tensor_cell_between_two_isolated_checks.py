"""The actual marked data cell appears only on the two isolated long checks."""
from check_disconnected_transitivity_on_the_permuted_regular_bit import (
    TernaryLift,ExactRegular,small_layout,run,propagate,infer,path,Refusal)


def paths():
    common = {0,1,14,18,20,24,26,30,31,32,33}
    l,m,r = {15,16,17},{21,23},{25,27,28,29}
    j = set(range(64))-l-m-r-{22}
    return [sorted(j),sorted(l|common),sorted(m|(common-{31})),sorted(r|common),
            [15,21,22,25,27],[16,17,22,23,28]]


def model():
    m,ker = small_layout()
    assert m.c.offset==1<<22
    todo = [sum(1<<i for i in s) for s in paths()]
    todo += [1<<i for i in range(64) if not (ker>>i&1)]
    todo += [(1<<23)|(1<<i)|1 for i in range(64) if ker>>i&1 and i not in (22,23)]
    piv,h = {},[]
    for row in todo:
        assert not ((row&ker).bit_count()&1)
        w = row
        while w and w.bit_length() in piv:
            w ^= piv[w.bit_length()]
        if w:
            piv[w.bit_length()] = w
            h.append(row)
    assert len(h)==63 and h[:6]==todo[:6]
    h.sort(key=int.bit_count)
    assert h[0]==1 and sum((row>>22)&1 for row in h)==2
    return ExactRegular(TernaryLift(64,h,m.c.offset,0),m.triples),ker


if __name__=="__main__":
    p = [path(s) for s in paths()]
    assert len(propagate(p,set(range(64))))==8
    try:
        infer(p,set(range(64)))
    except Refusal as e:
        assert "disconnected" in str(e)
    else:
        raise AssertionError("connected reader accepted")
    for flip in (0,1):
        run(True,flip,model,paths,connected=True)
