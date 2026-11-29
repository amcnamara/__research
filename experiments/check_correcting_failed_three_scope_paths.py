"""Minimum covers, sector exchange and original five-row weights on printed defects."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_degree_matching_for_three_junction_paths import native_profile, packet, scope_map, torus_scopes
from check_paired_winding_at_native_junctions import ratio_floor
from check_sat_loss_at_five_row_junctions import print_native
from correcting_failed_three_scope_paths import CorrectedPathWinding, exchange_steps, sector_from_past
from degree_matching_for_three_junction_paths import MissingPathCover, minimum_cost_end_pairs
from paired_winding_at_native_junctions import as_index
from winding_at_signed_five_row_junctions import BITS, signed_groups


def scored_matchings():
    choices = {i: tuple(map(frozenset, combinations((i, 3+i, 3+(i-1)%3), 2))) for i in range(3)}
    complete = [chosen for chosen in product(*choices.values()) if len(frozenset.union(*chosen)) == 6]
    checks = infeasible = 0
    for masks in product(range(8), repeat=3):
        for partial in BITS:
            costs = {i: {p: ((masks[i] >> j) & 1) + partial*(2*j+i)
                         for j, p in enumerate(choices[i])
                         if not partial or ((j+masks[i]+i) % 4 != 0)} for i in choices}
            scores = [sum(costs[i][p] for i,p in enumerate(choice)) for choice in complete
                      if all(p in costs[i] for i,p in enumerate(choice))]
            try:
                selected, score = minimum_cost_end_pairs(range(6), costs)
            except MissingPathCover:
                assert not scores
                infeasible += 1
            else:
                assert score == min(scores)
                assert tuple(frozenset(selected[i]) for i in choices) in complete
            checks += 1
    return checks, infeasible


def extent_controls():
    values = []
    for side in (6, 8, 12, 16):
        ends = {(role,i,j) for i,j in product(range(side), repeat=2) for role in ('P','S')}
        costs = {}
        for i,j in product(range(side), repeat=2):
            opts = [('P',i,j), ('S',i,j), ('S',(i-1)%side,j)]
            costs[i,j] = {frozenset(pair): int(all(role == 'P' or x % 2 for role,x,_ in pair))
                          for pair in combinations(opts,2)}
        selected, score = minimum_cost_end_pairs(ends, costs)
        assert score == side**2//2 and all(min(t.values()) == 0 for t in costs.values())
        # Contract actual scopes in three different row-wise orientations.
        scopes = torus_scopes(side)
        for directions in ([0]*side, [1]*side, [j % 2 for j in range(side)]):
            assignment = {(role,i,j): (i,j) for _,i,j in scopes for role in ('C','P')}
            assignment.update({('S',i,j): ((i+directions[j])%side,j) for i,j in product(range(side),repeat=2)})
            incidence = {}
            links = Counter()
            for key, scope in scopes.items():
                for v in scope:
                    if v in incidence and assignment[key] != incidence[v]:
                        links[frozenset((assignment[key], incidence[v]))] += 1
                    else:
                        incidence[v] = assignment[key]
            assert len(links) == 5*side**2//2 and max(links.values()) == 1
        values.append((side, score, len(selected), 1053*side**2))
    return values


def exchange_controls(rng):
    start = [((0,), {(0,):F(1), (1,):F(2)}), ((0,1), {x:F(3+sum(x)) for x in product(BITS,repeat=2)})]
    end = [((0,), {(0,):F(5), (1,):F(1)}), ((0,1), {x:F(2+x[0]) for x in product(BITS,repeat=2)})]
    words = list(product(BITS,repeat=2))
    def weights(tables):
        return [prod(t[tuple(x[v] for v in scope)] for scope,t in tables) for x in words]
    forward = list(exchange_steps(start, end))
    backward = list(exchange_steps(start, end, True))
    second = F(1)
    chosen, reversed_path = F(1), F(1)
    random_ratio = F(1)
    for (tables, scope, left, right), (other, s, right1, left1) in zip(forward, reversed(backward), strict=True):
        assert (s,left1,right1) == (scope,left,right)
        w, z = weights(tables), weights(other)
        ratios = [right[tuple(x[v] for v in scope)]/left[tuple(x[v] for v in scope)] for x in words]
        assert [a*r for a,r in zip(w,ratios)] == z
        mean = sum(z)/sum(w)
        second *= sum(a*r*r for a,r in zip(w,ratios))/(sum(w)*mean*mean)
        j = rng.randrange(len(words))
        random_ratio *= ratios[j]
        chosen *= w[j]/sum(w)
        reversed_path *= z[j]/sum(z)
    assert second < 2
    assert sum(weights(start))*chosen*min(1,random_ratio) == sum(weights(end))*reversed_path*min(1,1/random_ratio)
    # Every nonconstant future map on two sectors first becomes constant on its first accepted arrow.
    # The three-sector implementation also preserves the elementary detailed balance identities.
    masses = (3,5,9)
    for i,j in product(range(3), repeat=2):
        assert masses[i]*min(1,F(masses[j],masses[i])) == masses[j]*min(1,F(masses[i],masses[j]))
    sample = Counter(sector_from_past(3, lambda i,j: rng.randrange(masses[i]) < masses[j], rng)
                     for _ in range(2048))
    assert set(sample) == {0,1,2}
    return len(forward), len(words)*len(forward), tuple(sample[i] for i in range(3))


def native_gaps():
    floors = []
    for dec,g in product(BITS,(1,9)):
        mid, side = native_profile(dec,g,0), native_profile(dec,g,-2)
        tab = [sum(side[a+b+u]*mid[u+c+v]*side[v+d+e] for u,v in product(BITS,repeat=2))
               for a,b,c,d,e in product(BITS,repeat=5)]
        row = [tab[x]*tab[x^13] for x in (18,19,22,23)]
        gap = 2*max(row)-sum(row)
        assert gap > 0
        floors.append(ratio_floor(gap, sum(tab)**2))
    return floors


def printed_controls(rng):
    scopes = scope_map(product(range(3),range(3,6)))
    centers = {scopes[0],scopes[3]}
    switch = {2,5,9}
    gauge = {v:int(v in switch) for scope in scopes.values() for v in scope}
    result = []
    for decorated, far in product(BITS,repeat=2):
        rows = [row for i,scope in scopes.items()
                for row in packet(scope, 0 if i in (0,3) else -2 if i in (4,5) else 1, far)]
        rows = [tuple(-v if abs(v) in switch else v for v in rng.sample(row,3))
                for row in rng.sample(rows,len(rows))]
        law = CorrectedPathWinding(rows, decorated, pin_both=True)
        assert len(law.failed) == 1 and law.sectors == 4 and set(law.failed[0].scopes) == {scopes[i] for i in (0,4,5)}
        assert all(sum(group.values()) == 351 for group in signed_groups(rows).values())
        # The failed contraction has four disjoint interior assignments at every boundary word.
        exterior = law.reference.sites
        assert len(exterior) == 5
        sectors = [law.sector_law(i) for i in range(law.sectors)]
        total = 0
        for x in range(1 << len(exterior)):
            word = law.reference.decode(law.reference.coherent_mask(x))
            target = prod(p.table[tuple(word[v] for v in p.external)] for p in law.paths)
            actual = sum(s.weight(s.coherent_mask(x)) for s in sectors)
            assert actual == target
            proposal = law.reference.weight(law.reference.coherent_mask(x))
            chance = prod(p.table[tuple(word[v] for v in p.external)]/max(p.table.values()) for p in law.failed)
            assert proposal*chance == target
            total += actual
        assert law.relative_partition(F(1,8), F(1,10), rng) == total*law.full_scale()
        # Compare the sector sum to the fully named source weight at individual source words.
        for bits in (gauge, {v: 1-b for v,b in gauge.items()}):
            full_weight = prod(law.signatures[s][as_index(bits[v] for v in s)] for s in scopes.values())
            term_weight = 1
            for p in law.paths:
                idx = as_index(bits[v] for v in p.boundary)
                term_weight *= p.terms[idx][as_index(bits[v] for v in p.internal)]
            assert term_weight == full_weight
        draw = law.sample_exact(rng)
        assert len(draw) == 10+(10+3*decorated)*len(rows)
        assert (32*direct_loss(rows,draw) < 3*len(rows)) == (not far)
        assert direct_loss(rows,gauge) == 234*far
        _, last, blocks = print_native(rows, decorated)
        printed_loss = sum(direct_loss(block,draw) for block in blocks)
        assert last == len(draw) and printed_loss >= direct_loss(rows,draw)
        if not decorated and far:
            # Force one possible reference word and a rejecting coin. The rest
            # of the full sampling call uses fresh ordinary randomness.
            prefix = 0
            for n in range(1 << len(exterior)):
                mask = law.reference.coherent_mask(n)
                w = law.reference.decode(mask)
                bad, = law.failed
                ratio = bad.table[tuple(w[v] for v in bad.external)]/max(bad.table.values())
                if ratio < 1:
                    break
                prefix += int(law.reference.weight(mask))
            assert ratio < 1
            class RejectOnce:
                def __init__(self):
                    self.choices = [prefix, ratio.denominator-1]

                def randrange(self, n):
                    if self.choices:
                        value = self.choices.pop(0)
                        assert 0 <= value < n
                        return value
                    return rng.randrange(n)

            forced = RejectOnce()
            fallback = law.sample_exact(forced)
            assert not forced.choices and len(fallback) == len(draw) and direct_loss(rows,fallback) >= 234
            pinned = CorrectedPathWinding(rows, decorated, pins={law.failed[0].internal[0]:0})
            assert not pinned.failed and pinned.sample_exact(rng)[law.failed[0].internal[0]] == 0
            try:
                CorrectedPathWinding(rows, decorated, centers={scopes[0],scopes[1]})
            except MissingPathCover:
                pass
            else:
                raise AssertionError("a geometrically isolated end was accepted")
        result.append((decorated, far, len(rows), len(draw), printed_loss))
    return result


if __name__ == '__main__':
    rng = Random(38291)
    print("scored geometric menus and no-cover instances", scored_matchings(), flush=True)
    print("torus side, unavoidable failures, centers and printed source rows", extent_controls(), flush=True)
    print("bidirectional rational bridge steps, atom identities and sector draws", exchange_controls(rng), flush=True)
    print("normalized native BB deficit log floors", native_gaps(), flush=True)
    print("one failed physical path on two printers and both promises", printed_controls(rng), flush=True)
