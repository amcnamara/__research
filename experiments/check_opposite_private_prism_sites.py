"""Exercise the signed calibrated inputs, and count tiny cores independently."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_prism_hubs_with_one_extra_neighbor import model, program, RoutedLatin, rate
from reading_two_private_sites_on_remote_prism_hubs import (
    RotationFactors, active_graph, marker_bounds, prior, DEPTH, estimate, identify, joint,
)
from two_remote_switches_at_a_numbered_prism_pair import Arms


def data(mode):
    cells = [e for e in Arms(12,twins=True).core() if e not in [(3,4),(2,9)]]
    cells.extend((v,b) for v in range(4,14) for b in range(26,29))
    cells.extend((b,) for b in range(14,29))
    if mode=="detached":
        cells = [e for e in cells if e!=(0,4) and not (e[0]==4 and e[1] in (26,27,28))]
        cells += [(4,14)]
    elif mode=="edge":
        cells += [(4,9)]
    elif mode=="via":
        cells += [(4,29),(9,29)]
    else:
        assert mode=="erase"
    return cells


def signed(mode,inv):
    cells = data(mode)
    rec = model(program(cells,inv))
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,table = f.tables[f.at]
    z,t,p,q = identify(w,a,ports)
    assert f.scalar==1 and rec.inverted==inv and len(a[z])==len(a[t])==21
    assert [key for key,rows in table.items() if any(rec.marker in r for r in rows)]==[(0,0)]
    assert nx.is_isomorphic(nx.Graph(a),nx.Graph([e for e in cells if len(e)==2]))
    assert Counter(f.weights.values())=={(1,1):14+(mode=="via"),(2,1):15}
    common = a[z]&a[t]
    assert len(common)==20 and sum(w[v]==1 for v in common)==8
    assert (q in a[p])==(mode=="edge")
    assert sum(w[v]==1 for v in a[p]&a[q])==(mode=="via")
    fixed = [z,t,*ports,p,q]+[v for v in w if w[v]<1 and len(a[v])>=9]
    free = set(w)-set(fixed)
    assert len(fixed)==9 and all(not a[v]&free for v in free)
    rows = [[0,0] for _ in range(4)]
    by_mark = [[0]*4 for _ in range(2)]
    for bits in product(range(2),repeat=len(fixed)):
        active = {v for v,b in zip(fixed,bits,strict=True) if b}
        if any(a[v]&active for v in active):
            continue
        def count(absent):
            return prod(f.weights[i][int(i in active)] if i not in free or
                        i in absent or a[i]&active else sum(f.weights[i]) for i in w)
        j = bits[0]+2*bits[1]
        mark = int(not any(bits[2:4]))
        rows[j][mark] += count(set())
        if j==0 and not active&common:
            by_mark[mark][bits[4]+2*bits[5]] += count(common)
    fake = []
    for col,(r,b,c,d) in enumerate(by_mark):
        assert [row[col] for row in rows[1:]]==[r+c,r+b,r]
        gap = F(r*d-b*c,r+b+c+d)
        fake.append(r-gap)
        expected = 0 if mode=="detached" else (-1 if mode=="edge" or not col else 1)
        assert (gap>0)-(gap<0)==expected
    truth = rate(rows)
    wrong = rate(rows[:3]+[fake])
    assert (truth==wrong)==(mode=="detached")
    if mode=="edge":
        assert rows==[[292292550,3275270883],[253952,143360],[253952,143360],[221184,110592]]
    base = marker_bounds(rec.triples,rec.marker)
    assert base.kind=="00" and base.cells==len(cells)
    target = 1-truth if inv else truth
    miss = abs(base.coin(rec).probability()-target)
    assert miss>F(271,1000)
    for attempt,reason in [(prior,"one private contact"),
                           (lambda r:RoutedLatin(r.triples,r.marker),"pendant")]:
        try:
            attempt(rec)
        except ValueError as err:
            assert reason in str(err)
        else:
            raise AssertionError("earlier reader accepted")
    coin,h,n = estimate(rec)
    assert h==2 and n<=56
    assert abs(coin.probability()-target)<=coin.error<F(233,1000)
    draws = Counter(coin.draw(Random(seed)) for seed in range(4096))
    assert set(draws)==set(product(range(2),repeat=2))
    print(mode,inv,base.cells,rows,by_mark,truth,"product minus true",float(wrong-truth),
          "old miss",float(miss),"h,visits",h,n,"new",float(coin.probability()),float(coin.error),draws)


if __name__=="__main__":
    for mode,inv in product(("edge","erase","via","detached"),range(2)):
        signed(mode,inv)
