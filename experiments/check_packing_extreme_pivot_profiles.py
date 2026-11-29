"""Check signed realizability, stability and the padding gap on actual balanced clauses."""

from fractions import Fraction as Q
from itertools import combinations, groupby, product
from math import comb, prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from critical_bias_of_independent_exterior_components import bank_cost
from packing_extreme_pivot_profiles import CRITICAL_FRACTION as F, H0, PackingPivots
from polarizing_a_subset_of_the_named_pivots import MarkedPivots
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


def triangle_prices():
    atoms = [v for v in product((-1,1),repeat=3) if prod(v)==1]
    means = [tuple(sum(w*x[i] for w,x in zip(weights,atoms)) for i in range(3))
             for weights in product(range(5),repeat=4) if sum(weights)==4]
    checks = 0
    for target in product((-1,0,1),repeat=3):
        minimum = None
        for pos,neg in product(means,repeat=2):
            error = sum(abs(a-4*t)+abs(b+4*t) for a,b,t in zip(pos,neg,target))
            minimum = error if minimum is None else min(error,minimum)
            checks += 1
        assert minimum == (8 if sum(bool(t) for t in target)>=2 else 0)
    return checks


def repair_counts():
    checks = 0
    for n in range(3,7):
        edges = tuple(combinations(range(n),2))
        triangles = [sum(1 << edges.index(e) for e in combinations(t,2)) for t in combinations(range(n),3)]
        maximum = [0]*(1 << len(edges))
        adjacent = [sum(1 << j for j,v in enumerate(edges) if set(e)&set(v)) for e in edges]
        for mask in range(1,len(maximum)):
            slot = (mask & -mask).bit_length()-1
            maximum[mask] = max(maximum[mask ^ (1<<slot)],1+maximum[mask & ~adjacent[slot]])
            bad = sum((mask&t).bit_count() >= 2 for t in triangles)
            assert mask.bit_count()-maximum[mask] <= 2*bad
            assert bool(bad) == (mask.bit_count() != maximum[mask])
            checks += 1
    return checks


def graphic_controls():
    checks = supports = 0
    for n in range(3,6):
        edges = tuple(combinations(range(n),2))
        closures = []
        for mask in range(1<<len(edges)):
            partition = nx.utils.UnionFind(range(n))
            for i,(u,v) in enumerate(edges):
                if mask>>i & 1:
                    partition.union(u,v)
            closures.append(sum(1<<i for i,(u,v) in enumerate(edges) if partition[u]==partition[v]))
        representatives = {closures[mask] for mask in range(len(closures)) if mask.bit_count()<=n-1}
        assert representatives == set(closures)
        supports += len(representatives)
        for f in (Q(1,7),Q(2,5),Q(5,6)):
            bridges = outside = Q(0)
            for mask,closure in enumerate(closures):
                k = mask.bit_count()
                weight = f**k*(1-f)**(len(edges)-k)
                outside += weight*(len(edges)-closure.bit_count())
                bridges += weight*sum((mask>>i)&1 and not ((closures[mask^(1<<i)]>>i)&1)
                                      for i in range(len(edges)))
                checks += 1
            assert outside*f == (1-f)*bridges and bridges <= n-1
    rho = Q(1200,2**25)
    assert 3/rho < 2**17 and 500**10>2**89
    assert Q(89,6250)-17*rho>Q(1,75)
    assert Q(624*40,2**25) < Q(746,10**6)
    return checks,supports


def rate_stability():
    rng = Random(384145)
    g = Q(2827113262629833,1441151880758558720)
    stars = 0
    for _ in range(60):
        supply = []
        # Complementing the rates enforces exact global mean one quarter.
        for _ in range(5):
            center = rng.choice([(Q(1,4),Q(1,4)),(Q(0),Q(1,2)),(Q(1,2),Q(0))])
            row = [center[i//15] if rng.randrange(8) else Q(rng.randrange(13),24) for i in range(30)]
            supply.extend((row,[Q(1,2)-p for p in row]))
        bad_sum = incomplete_sum = error_sum = fraction = deficit = Q(0)
        slack = Q(0)
        for row in supply:
            rounded = [(max(0,1-4*p),1-abs(4*p-1),max(0,4*p-1)) for p in row]
            intact = prod(w[1] for w in rounded)
            ideal = [intact]
            good = intact
            target = [[Q(1,4)]*30]
            for order in (list(range(30)),list(range(29,-1,-1))):
                zero = prod(rounded[i][0] for i in order[:15])
                good += zero*prod(1-rounded[i][0] for i in order[15:])
                ideal.append(zero*prod(rounded[i][2] for i in order[15:]))
                target.append([Q(0) if i in order[:15] else Q(1,2) for i in range(30)])
            best = max(range(3),key=lambda j:ideal[j])
            off = 1-sum(ideal)
            assert 1-ideal[best] <= 3*off
            err = sum(4*abs(p-t) for p,t in zip(row,target[best]))/30
            assert err <= 6*off
            d = Q(sum(max(0,Q(1,4)-p) for p in row),30)
            price = bank_cost(tuple(row[:15]),tuple(row[15:]))/30
            slack += price-H0*(1-8*d)
            bad_sum += 1-good
            incomplete_sum += off
            error_sum += err
            fraction += int(best!=0)
            deficit += d
            stars += 1
        assert bad_sum*g <= slack and incomplete_sum <= 31*bad_sum
        assert abs(fraction-8*deficit) <= 2*error_sum
    # The rational constants used to turn a normalized near-minimum into a packing.
    assert H0 < Q(1,10) and g > Q(1,600)
    assert 1+(2+30*1022)*6*(31*540+120) < 10**10
    return stars


def exact_matching(triples):
    def disjoint(group):
        return all(len({t[c] for t in group}) == len(group) for c in range(3))
    return max(k for k in range(len(triples)+1) if any(disjoint(g) for g in combinations(triples,k)))


def hard_cores():
    rng = Random(297033)
    inputs = [
        [(0,0,0),(0,1,1),(1,0,1),(1,1,0)],
        [(0,0,0),(0,1,1),(1,0,1),(1,1,1)],
        [(0,0,0),(0,1,1),(0,2,2),(1,0,1),(2,0,2)],
        [(0,0,0),(1,1,1),(2,2,2)],
    ]
    checked = literals = 0
    scores = []
    for triples in inputs:
        template = PackingPivots(triples)
        rows = tuple(template.rows())
        model = ExteriorComponents(rows)
        assert nx.is_connected(model.interaction)
        assert literal_score(rows,dict.fromkeys((abs(x) for row in rows for x in row),1))==0
        assert max(map(len,model.sites.values())) <= 3
        # Canonical extension of every subset of triple-pivots chooses one private leaf per doubleton.
        leaves = {len(triples)+2+3*j for j in range(template.doubletons)}
        maximum = 0
        for mask in range(1<<len(triples)):
            chosen = {i+1 for i in range(len(triples)) if mask >> i & 1}
            marked = chosen | leaves
            legal = all(len(set(group)&marked)<=1 for group in template.groups)
            try:
                law = MarkedPivots(model,marked)
            except ValueError:
                assert not legal
            else:
                assert (not law.leaks) == legal
                if legal:
                    maximum = max(maximum,len(marked))
                    assert law.mean == 30*(template.pivots-len(marked))*H0
            checked += 1
        assert maximum == template.doubletons+exact_matching(triples)
        for _ in range(45):
            marked = {p for p in model.pivots if rng.randrange(3)==0}
            legal = all(len(set(group)&marked)<=1 for group in template.groups)
            try:
                law = MarkedPivots(model,marked)
            except ValueError:
                assert not legal
            else:
                assert bool(law.leaks) != legal
            checked += 1
        if triples == inputs[0]:
            marks = leaves | {1}
            for decorated in (False,True):
                received,rename = transformed([r for block in print_native(rows,decorated)[2] for r in block],rng)
                source,kind,mapping = recover_printed_junctions(received)
                law = MarkedPivots(ExteriorComponents(source),[abs(rename[p]) for p in marks])
                assert not law.leaks and len(marks)==maximum
                loss,raw = law.word()
                assert literal_score(received,_physical_word(received,source,kind,mapping,raw,loss))==loss
                literals += len(received)
        scores.append((len(triples),template.doubletons,maximum))
    return checked,scores,literals


def padding():
    number = comb(1024,2)
    gap_per = F*number-512
    assert 347 < gap_per < 348
    checks = 0
    for n in (11,101,10001,10**6,10**8):
        for gamma in (Q(1,2),Q(1,50),Q(1,500)):
            for a in (0,1,n,2*n,3*n):
                for old in (n,2*n,3*n):
                    pivots = old+3*a
                    copies = ((1-gamma/2)*n+a-F*pivots)//gap_per
                    total = pivots+copies*number
                    upper = n+a+512*copies
                    lower = (1-gamma)*n+a+512*copies
                    assert copies >= 0 and total < 6100*n
                    assert upper-F*total >= gamma*n/2
                    if n>=4*gap_per/gamma:
                        assert F*total-lower >= gamma*n/4
                    checks += 1
    instance = PackingPivots([(1,1,1),(1,2,2)])
    for m in (2,1500,10**6):
        t = instance.gap_padding(m,Q(1,10))
        assert 0 <= (Q(19,20)*m+instance.doubletons-F*instance.pivots)-t*gap_per < gap_per
    assert Q(305,comb(611,2)) < F < Q(305,comb(610,2))
    return checks,float(gap_per),[float(Q(305,comb(n,2))) for n in (610,611)]


def streamed_cliques():
    counts = []
    for order in (610,611,1024):
        template = PackingPivots(())
        size = comb(order,2)
        rows = pivots = 0
        for p,it in groupby(template.rows(padding=1,order=order),key=lambda row:abs(row[0])):
            block = list(it)
            assert len(block)==30 and sum(row[0]>0 for row in block)==15
            assert all(a>size and b>size for _,a,b in block)
            assert len({v for _,a,b in block for v in (a,b)})==60
            assert p==pivots+1
            rows += len(block)
            pivots += 1
        assert rows==30*size and pivots==size
        counts.append(rows)
    return counts


if __name__ == "__main__":
    print("signed triangle prices and clique mark repairs",triangle_prices(),repair_counts(),flush=True)
    print("sampled edge closures and generated flats",graphic_controls(),flush=True)
    print("fractional rates and independent-rounding stability",rate_stability(),flush=True)
    print("received core profile tests, matching offsets and native rows",hard_cores(),flush=True)
    print("gap calibrations, padding deficit and 610/611 densities",padding(),flush=True)
    print("streamed actual degree-thirty padding rows",streamed_cliques(),flush=True)
