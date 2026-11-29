"""Check literal rounding, recognition, threshold separation and both original printers."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from conditional_implication_moments import restrict, solve_gf2
from q_horn_guard_conflicts_and_rooted_right_components import find_weights
from quadratic_horn_weights_on_signed_pivot_clauses import (
    deletion_statistics, fair_star_score, literal_weight, pair_orientation, qhorn_word,
    row_slack, saturated_chart, saturated_word, solve_received_clauses,
)
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def rounding_law():
    for p,a,b in product(range(3),repeat=3):
        pa,pb = F(a,2),F(b,2)
        slack = F(row_slack(p+a+b),2)
        if p == 2:
            assert slack >= pa*(1-pb)+pb*(1-pa)
        if p == 1:
            assert slack >= pa*pb/2
    for half in (1,2,3):
        total = 0
        for word in product(range(2),repeat=4*half):
            pairs = list(zip(word[::2],word[1::2]))
            a = sum(x != y for x,y in pairs[:half])
            b = sum(x != y for x,y in pairs[half:])
            t = sum(x*y for x,y in pairs)
            total += min(2*a,2*b,t)
        assert F(total,2**(4*half+1)) == fair_star_score(half)
    mean = fair_star_score()
    assert mean == F(1031584045726486755,288230376151711744)
    eta = F(1,2**48)
    assert F(1,4)+(mean-F(1,25)-75*eta)/60 > F(3089,10000)
    # log(2)<7/10. The original L schedule pays at most 5.01e-12 P for conditioning.
    exponent = 2*F(1,25*15)**2-F(60*7,10*3571320)-F(501,10**14)
    assert exponent > F(2,10**6)
    return mean,exponent


def checked_orientation(rows,n):
    weights,omitted = pair_orientation(rows)
    brute = find_weights(rows,n)
    assert (not omitted) == (brute is not None)
    if not omitted:
        word = qhorn_word(rows,weights)
        sat = any(not literal_score(rows,dict(zip(range(1,n+1),bits))) for bits in product(range(2),repeat=n))
        assert (word is not None) == sat
    return len(omitted)


def recognition(rng):
    universe = list(product((-1,1),(-2,2),(-3,3)))
    for mask in range(256):
        selected = [row for i,row in enumerate(universe) if mask >> i & 1]
        checked_orientation(selected,3)
    for _ in range(180):
        n = rng.randrange(3,7)
        clauses = [tuple(s*v for s,v in zip(signs,names))
                   for width in (1,2,3) for names in combinations(range(1,n+1),width)
                   for signs in product((-1,1),repeat=width)]
        checked_orientation(rng.sample(clauses,rng.randint(1,20)),n)
    return 256,180


def conditioning():
    # Every site has two occurrences of either sign in this four-row sharp case.
    rows = [(1,2,3),(1,-2,-3),(-1,2,-3),(-1,-2,3)]
    seen = set()
    for bits in product(range(3),repeat=3):
        weights = dict(zip((1,2,3),bits))
        d,slack = deletion_statistics(rows,weights)
        assert slack == 4*d-len(rows)
        if all(w != 1 for w in bits):
            even = sum(sum(literal_weight(l,weights) for l in row)%4 == 0 for row in rows)
            assert slack == 2*even
        seen.add(d)
    assert min(seen)==1 and checked_orientation(rows,3)==4
    for values in product((None,0,1),repeat=3):
        pins = {i+1:b for i,b in enumerate(values) if b is not None}
        residual = restrict(rows,pins)
        settled = len(rows)-len(residual)
        for w in product(range(3),repeat=3-len(pins)):
            free = dict(zip((v for v in (1,2,3) if v not in pins),w))
            d = deletion_statistics(residual,free)[0]
            assert 4*(d+settled)>=len(rows)
        _,removed = pair_orientation(residual)
        assert len(removed)+4*settled>=len(rows)
    return sorted(seen)


def mixed_chain(length):
    pivots = list(range(1,2*length+2))
    t1,t2 = 2*length+2,2*length+3
    # All but the all-zero corner are forbidden on this actual three-site scope.
    rows = [tuple(v*(-1 if b else 1) for v,b in zip((1,t1,t2),bits))
            for bits in product(range(2),repeat=3) if any(bits)]
    fresh = t2+1
    prev = None
    for i in range(length):
        r,p = 2*i+2,2*i+3
        a,b,h = fresh,fresh+1,fresh+2
        fresh += 3
        rows.append((r,t1,t2) if prev is None else (r,-prev,t2))
        rows.append((-r,h,t1))
        rows.extend((-p,s*a,t*b) for s,t in product((-1,1),repeat=2))
        rows.extend(((-r,a,b),(-r,-a,b),(-r,a,-b)))
        prev = h
    return pad(rows,pivots,fresh)


def clique_cells(count, perfect):
    rows = []
    half_sites = set()
    fresh = 2*count+1
    join = None
    for i in range(count):
        core = list(range(fresh,fresh+6))
        fresh += 6
        if join is not None:
            core[0] = join
        join = core[1]
        binary = list(range(fresh,fresh+6))
        fresh += 6
        half_sites.update(binary)
        for a,b in combinations(range(6),2):
            sign = 1 if (b-a)%6 in (1,5) else -1
            for flip in (0,1):
                epsilon = -sign if flip else sign
                p = 2*i+1+flip
                rows.append((p,epsilon*core[a],epsilon*core[b]))
                rows.append((-p,epsilon*binary[a],(-epsilon if perfect else epsilon)*binary[b]))
    return rows,half_sites


def clique_word(rows):
    degree = Counter(abs(v) for row in rows for v in row)
    graph = nx.Graph()
    for row in rows:
        graph.add_edge(*(abs(l) for l in row if degree[abs(l)] != 30))
    components = list(nx.connected_components(graph))
    if len(components)>10:
        raise ValueError("the finite half-mask audit exceeds its enumeration budget")
    best = None
    for mask in range(1 << len(components)):
        half = set().union(*(c for i,c in enumerate(components) if mask >> i & 1))
        weights = saturated_chart(rows,half)
        if weights is not None:
            candidate = saturated_word(rows,weights,exact_bits=6)
            if best is None or candidate[0] < best[0]:
                best = candidate
    return best


def native(rows,decoder,rng):
    scores = []
    for decorated in (False,True):
        physical = [r for block in print_native(rows,decorated)[2] for r in block]
        hidden,_ = transformed(physical,rng)
        recovered,kind,mapping = recover_printed_junctions(hidden)
        cost,word = decoder(recovered)
        physical_word = _physical_word(hidden,recovered,kind,mapping,word,cost)
        assert literal_score(hidden,physical_word) == literal_score(recovered,word) == cost
        scores.append((len(hidden),cost))
    return scores


def controls(rng):
    rows = mixed_chain(7)
    word,cost,omitted,pins,halves = solve_received_clauses(rows)
    assert cost == omitted == 0 and pins == 3 and halves >= 14
    assert literal_score(rows,word) == 0
    assert solve_gf2((sum(1 << (abs(l)-1) for l in row),1^(sum(l<0 for l in row)%2))
                     for row in rows) is None
    def chain_decoder(source):
        out = solve_received_clauses(source)
        return out[1],out[0]
    chain_scores = native(rows,chain_decoder,rng)
    paired = []
    for perfect in (False,True):
        rows,half = clique_cells(3,perfect)
        signs = Counter(v for row in rows for v in row)
        assert all(n == signs[-v] for v,n in signs.items())
        weights = saturated_chart(rows,half)
        assert weights is not None and deletion_statistics(rows,weights) == (45,0)
        expected = 0 if perfect else 18
        assert clique_word(rows)[0] == expected
        scores = native(rows,clique_word,rng)
        assert all(score == expected for _,score in scores)
        paired.append(scores)
    # Independently enumerate every six-clique word and both red regularities.
    for truth in product(range(2),repeat=6):
        k = sum(truth)
        for reverse in (False,True):
            bad = sum((truth[a] == truth[b] == int(((b-a in (1,5)) == reverse)))
                      for a,b in combinations(range(6),2))
            degree = 3 if reverse else 2
            assert bad == 3*degree-degree*k+comb(k,2) and bad >= 3
    return chain_scores,(pins,halves),paired


if __name__ == "__main__":
    rng = Random(11472)
    print("Exact fair star price and residual Hoeffding exponent",rounding_law(),flush=True)
    print("Explicit q-Horn recognition versus exhaustive weight and word searches",recognition(rng),flush=True)
    print("Four-row sharp deletion costs and all pin branches",conditioning(),flush=True)
    print("Hidden mixed implication chain and matched quarter-deletion controls",controls(rng),flush=True)
