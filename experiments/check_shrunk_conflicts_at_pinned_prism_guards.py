"""One feasible prefix declined by full active supports in the fixed learning order."""
from types import SimpleNamespace

from check_horn_search_across_many_prism_selectors import (
    BoundaryExtension,HornJoins,cell,hit,learn)


def hazard():
    rows = [(-x,4) for x in (1,2,3)]+[(-4,5),(-5,6),(-6,4)]
    for j,c in enumerate(((1,-2,-3),(-1,2,-3),(-1,-2,3),(1,2,3))):
        a = 7+j*9
        rows.extend(tuple((1 if x>0 else -1)*(a-1+abs(x)) for x in e) for e in cell())
        for i,t in enumerate(c):
            start = a+3*i if j<3 else a
            rows.append((t,start,start+1))
    return tuple(rows)


if __name__=="__main__":
    rows = hazard()
    current = HornJoins(rows)
    pins = {34:0,35:0}
    try:
        HornJoins(rows,shrink=False)
    except ValueError as err:
        assert "no certified common" in str(err)
    else:
        raise AssertionError("coarse sign test accepted")
    large = learn(current.names,current.binary,current.sites,pins,False)
    small = learn(current.names,current.binary,current.sites,pins,True)
    assert large==("decline",3,[(1,2,3),(-3,-2,1),(-3,-1,2),(-2,-1,3)])
    assert small==("solved",0,[(1,),(2,),(-2,-1,3)])
    result = current.solve(pins)
    assert all(result[x] for x in (1,2,3)) and all(hit(row,result) for row in rows)
    print("full versus subsumption",large,small)
    try:
        BoundaryExtension(SimpleNamespace(n=42,clauses=rows))
    except ValueError as exc:
        assert "no accepted two-selector" in str(exc)
    else:
        raise AssertionError("earlier reader accepted")
    from check_horn_search_across_many_prism_selectors import forward,HornPair
    for inv in (False, True):
        rec = forward(42,rows,inv)
        reader = HornPair(rec)
        primary = reader.other.solve(pins)
        assert primary[:3]==(1,1,1)
        chosen = reader.g.lift(reader.g.complete(primary))
        assert (rec.marker in chosen)^rec.inverted
        assert all(len({rec.triples[i][j] for i in chosen})==len(rec.triples)//3 for j in range(3))
        print("inversion, labelled rows, primary prefix",inv,len(rec.triples),primary[:6])
