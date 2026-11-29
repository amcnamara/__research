"""Check the signed-box oracle and a compact print where both constant pivot references fail."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, count, product
from math import comb
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from critical_bias_of_independent_exterior_components import two_rate
from named_affine_couplings_at_opposite_pivot_rows import matching_sections
from projecting_component_edge_correlations_into_pivot_boxes import (
    InfeasibleBox, critical_box_word, physical_box_word, projected_bank, signed_cut_vertices,
)
from small_components_of_the_balanced_exterior import ExteriorComponents


def oracle_controls():
    rng = Random(125933)
    models = atoms = checks = negative = 0
    for n in range(3,8):
        sites = tuple(range(1,n+1))
        edges = list(combinations(sites,2))
        for trial in range(12):
            rows = [(50+i,a if rng.randrange(2) else -a,b if rng.randrange(2) else -b)
                    for i,(a,b) in enumerate(edges) if b==a+1 or rng.randrange(3)==0]
            cuts = signed_cut_vertices(sites,rows)
            masses = [rng.randrange(1,8) for _ in cuts]
            target = [sum(w*v[i] for w,v in zip(masses,cuts))/Q(sum(masses)) for i in range(len(rows))]
            box = [(x if i%2 else -1, x) for i,x in enumerate(target)]
            tol = Q(1,12)
            bank,t,err = projected_bank(sites,rows,box,tol)
            assert t <= (4*len(rows)/tol**2).__ceil__() and err <= tol
            assert sum(w for _,w in bank) == 1
            for j,s in enumerate(sites):
                assert sum(w for x,w in bank if (x >> j) & 1) == Q(1,2)
            for (lo,hi),(_,a,b) in zip(box,rows):
                moments = sum(w*(1 if ((x>>(abs(a)-1))^(x>>(abs(b)-1))^(a<0)^(b<0))&1 == 0 else -1)
                              for x,w in bank)
                assert lo-tol <= moments <= hi+tol
                checks += 1
            atoms += len(bank)
            models += 1
    for n in (3,4,5,6,7):
        sites = tuple(range(1,n+1))
        rows = [(80+i,u,v) for i,(u,v) in enumerate(combinations(sites,2))]
        bounds = [(Q(-1),Q(-1))]*len(rows)
        try:
            projected_bank(sites,rows,bounds,Q(1,8))
        except InfeasibleBox as exc:
            vertices = signed_cut_vertices(sites,rows)
            values = [sum(x*y for x,y in zip(v,exc.direction)) for v in vertices]
            assert min(values) == exc.vertex_minimum > exc.box_maximum == -sum(exc.direction)
            negative += 1
        else:
            raise AssertionError("the complete negative triangle must separate")
    return models, atoms, checks, negative


def clique_tile():
    edges = list(combinations(range(5),2))
    rows = []
    for i,(a,b) in enumerate(edges):
        sign = 1 if (b-a) in (1,4) else -1
        for c in range(30):
            start = 11+5*c
            rows.append((i+1 if c<15 else -(i+1), sign*(start+a), sign*(start+b)))
    return tuple(rows)


def clique_boundaries(rows):
    edges = list(combinations(range(5),2))
    demands = []
    cuts = []
    for x in range(32):
        flags = 0
        cut = 0
        for i,(a,b) in enumerate(edges):
            s = int((b-a) not in (1,4))
            if ((x>>a)&1) == s and ((x>>b)&1) == s:
                flags |= 1 << i
            cut |= (((x>>a)^(x>>b)) & 1) << i
        demands.append(flags)
        cuts.append(cut)
        assert 4*flags.bit_count() == 10+((2*x.bit_count()-5)**2-5)//2
    outcomes, parity = [], []
    opposite = (1<<10)-1
    for p in range(1<<10):
        outcomes.append(15*(min((p&f).bit_count() for f in demands)+
                            min(((p^opposite)&f).bit_count() for f in demands)))
        parity.append(15*(min((p^r).bit_count() for r in cuts)+
                          min((p^opposite^r).bit_count() for r in cuts)))
    assert min(parity) == 60 and min(outcomes) == 0 and outcomes[0] == outcomes[-1] == 30
    model = ExteriorComponents(rows)
    assert not matching_sections(model)
    for bit in (0,1):
        cost,word = model.complete_pivots(dict.fromkeys(model.pivots,bit),5)
        assert cost == literal_score(rows,word) == 30
    # A separate simple bipartite reference: all 10-bit hub sign patterns at different leaves.
    minority = [min((z&31).bit_count(),(z>>5).bit_count()) for z in range(1024)]
    assert all(sum(minority[x^y] for y in range(1024)) == 1930 for x in range(1024))
    assert Q(15*1930,30*10*1024) == Q(193,2048) > Q(3,32)
    return len(outcomes), outcomes.count(0), sum(k*32<3*len(rows) for k in outcomes), min(parity), 1024**2


def torus(rows,side):
    fresh = 200
    joins = {}
    for i,j in product(range(side),repeat=2):
        cell = i*side+j
        for color,nxt in ((j%2,i*side+(j+1)%side), (2+i%2,((i+1)%side)*side+j)):
            port = 11+5*color
            joins[nxt*fresh+port] = cell*fresh+port
    return [tuple((1 if v>0 else -1)*joins.get(cell*fresh+abs(v),cell*fresh+abs(v)) for v in row)
            for cell in range(side**2) for row in rows]


def received_controls():
    rows = clique_tile()
    rng = Random(62511)
    ranges = []
    for reference in (dict.fromkeys(range(1,11),0), dict.fromkeys(range(1,11),1),
                      {p:rng.randrange(2) for p in range(1,11)}):
        k,w,mean,rates,cert = critical_box_word(rows,reference=reference)
        assert literal_score(rows,w) == k <= mean < Q(3*len(rows),32)
        for (p,_,_),v in rates.items():
            target = Q(1,5) if reference[abs(p)]==(p<0) else Q(3,10)
            assert abs(v-target) <= Q(1,400)
        ranges.append((float(mean),k,max(t for t,e in cert.values())))
    micro = []
    for decorated in (False,True):
        printed = [r for part in print_native(rows,decorated)[2] for r in part]
        received,_ = transformed(printed,rng)
        k,w,mean,rates,cert = physical_box_word(received)
        assert literal_score(received,w) == k <= mean < Q(3*len(rows),32)
        assert abs(sum(rates.values())/len(rows)-Q(1,4)) <= Q(1,400)
        micro.append((len(received),k))
    joined = torus(rows,4)
    model = ExteriorComponents(joined)
    assert max(map(len,model.sites.values())) == 9 and nx.is_connected(model.interaction)
    assert not matching_sections(model)
    k,w,mean,_,runs = critical_box_word(joined)
    assert literal_score(joined,w) == k <= mean < Q(3*len(joined),32)
    assert two_rate(Q(1,5),Q(3,10)) + Q(1,400) < Q(3,32)
    return ranges,micro,(len(joined),float(mean),k,max(t for t,_ in runs.values()))


def scalar_references():
    # Four genuine row parities at each pivot on overlapping named triangle components.
    pairs = list(combinations(range(3),2))
    scores = demands = 0
    cases = 0
    for word in range(1<<12):
        parity_diffs, demand_diffs = [], []
        for p,(i,j) in enumerate(pairs):
            parts = []
            for c in range(4):
                a = ((word>>(3*c+i))&1) ^ ((p+c)%3==0)
                b = ((word>>(3*c+j))&1) ^ ((p+c)%2==0)
                parts.append((1 if a==b else -1,int(a==b==0)))
            parity_diffs.append(sum(s*(1 if c<2 else -1) for c,(s,_) in enumerate(parts)))
            demand_diffs.append(sum(s*(1 if c<2 else -1) for c,(_,s) in enumerate(parts)))
        for vals in (parity_diffs,demand_diffs):
            best = max(sum(a*b for a,b in zip(ref,vals)) for ref in product((-1,1),repeat=3))
            assert best == sum(map(abs,vals))
            cases += 8
        scores += sum(map(abs,parity_diffs))
        demands += sum(map(abs,demand_diffs))
    assert Q(scores,12*2**12) == Q(comb(4,2),2**4)
    assert Q(demands,12*2**12) == Q(1,4)-2*two_rate(Q(1,4),Q(1,4),2)
    eta = Q(1,2**25)
    for edits,exponent in ((Q(0),1600),(Q(1,100),20000)):
        effective = Q(31,1000)-32*eta-2*edits
        assert effective**2/2 > (1200*eta+Q(1,exponent))*Q(7,10)
    effective = Q(78,10000)-18*eta
    assert effective**2/(30*(Q(1,4)+18*eta)) > (40*eta+Q(1,30*3500))*Q(7,10)

    # A maximizing polarity at the named all-one word, and a forbidden negative clique margin.
    n = 34
    edges = list(combinations(range(1,n+1),2))
    fresh = count(n+len(edges)+1)
    rows = []
    for k,(a,b) in enumerate(edges,1):
        p = n+k
        rows.append((p,a,b))
        for _ in range(14):
            rows.append((p,-next(fresh),next(fresh)))
        for _ in range(15):
            rows.append((-p,next(fresh),next(fresh)))
    model = ExteriorComponents(rows)
    raw = dict.fromkeys((abs(v) for row in rows for v in row),1)
    assert literal_score(rows,raw) == 0
    signed = Counter()
    for p,a,b in model.rows:
        signed[abs(p)] += (1 if p<0 else -1)*(1 if (a<0)==(b<0) else -1)
    assert set(signed.values()) == {28} and min(((2*k-n)**2-n)//2 for k in range(n+1)) == -17
    assert Q(17,len(edges)) == Q(1,33) < Q(4,125)-Q(1,100000)
    return cases, len(rows), Q(sum(signed.values()),len(rows)), Q(1,33)


if __name__ == "__main__":
    print("feasible signed boxes, atoms, true rates and strict separating controls", oracle_controls(),flush=True)
    print("pivot boundaries, perfect, passing, minimum parity errors, bipartite hub-leaf choices",
          clique_boundaries(clique_tile()),flush=True)
    print("true conditional costs and steps, microscopic scores, joined score", received_controls(),flush=True)
    print("complete reference comparisons, positive obstructed rows, reference score and cube radius bound",
          scalar_references(),flush=True)
