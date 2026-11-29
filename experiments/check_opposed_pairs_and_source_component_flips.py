"""Exact protected-edge laws, optimal signed flips, and printed native word controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod, sqrt
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from opposed_pairs_and_source_component_flips import (
    MIXED_CORNERS, ODD_CORNERS, ComponentRepair, bridge_majority_word, bridge_optimum_weights,
    bridged_parity_packets, choose_pairs, loose_packet_tree, opposed_pairs, packet,
    reach_probability, repair_equality_tree, truth,
)


def local_options(rows,seed):
    options = [opposed_pairs(row,seed) or (None,) for row in rows]
    denominator = prod(map(len,options))
    counts, representatives = Counter(), {}
    for pairs in product(*options):
        parts = tuple(sorted(ComponentRepair(rows,seed,pairs).masks))
        counts[parts] += 1
        representatives[parts] = pairs
    return [(parts,representatives[parts],F(count,denominator)) for parts,count in counts.items()]


def exact_trees():
    checks = binary = 0
    for corners in (ODD_CORNERS,MIXED_CORNERS):
        for k in (1,2):
            rows = loose_packet_tree(k,corners)
            blocks = [rows[i:i+len(corners)] for i in range(0,len(rows),len(corners))]
            masses = Counter()
            for seed in range(1<<(2*k+1)):
                for cases in product(*(local_options(block,seed) for block in blocks)):
                    all_pairs = sum((case[1] for case in cases),())
                    problem = ComponentRepair(rows,seed,all_pairs)
                    cost, word = problem.minimum()
                    masks = literal_masks(rows)
                    assert cost == loss(masks,word)
                    for flips in range(1<<len(problem.masks)):
                        assert loss(masks,problem.lift(flips)) == loss(literal_masks(problem.residual),flips)
                    witness = problem.binary_witness()
                    assert (witness is not None) == (cost==0)
                    if witness is not None:
                        assert loss(masks,witness)==0
                    binary += 1
                    masses[cost] += prod(case[2] for case in cases)/(1<<(2*k+1))
                    checks += 1
            expected = Counter()
            for j in range(k+1):
                if corners == ODD_CORNERS:
                    expected[min(j,k-j)] += F(comb(k,j),2**k)
                else:
                    expected[j] += F(comb(k,j)*45**j*19**(k-j),64**k)
            assert masses == expected
    return checks,binary


def finite_bridges():
    counts = cases = 0
    for k in (1,2,3):
        rows = bridged_parity_packets(k)
        masks = literal_masks(rows)
        observed = Counter()
        for seed in range(1<<(4*k-1)):
            # All individual protected choices in a four-odd packet induce the same component.
            fixed = tuple((opposed_pairs(row,seed) or (None,))[0] for row in rows[:4*k])
            options = [opposed_pairs(row,seed) or (None,) for row in rows[4*k:]]
            for bridges in product(*options):
                chosen = fixed+bridges
                problem = ComponentRepair(rows,seed,chosen)
                optimum, _ = problem.minimum()
                word = bridge_majority_word(k,seed,chosen)
                assert loss(masks,word) == optimum
                observed[optimum] += F(1, (1<<(4*k-1))*prod(map(len,options)))
                cases += 1
        weights = bridge_optimum_weights(k)
        assert observed == {i:F(w,sum(weights)) for i,w in enumerate(weights) if w}
        counts += len(weights)
    return cases,counts


def crossing_frames():
    checks = 0
    scope = (1,2,3)
    for seed in range(8):
        for cut in range(1,7):
            for corners in (ODD_CORNERS,MIXED_CORNERS):
                forced = 0
                crosses = F(0)
                for row in packet(scope,corners):
                    options = opposed_pairs(row,seed)
                    values = [((cut>>(u-1))^(cut>>(v-1)))&1 for u,v in options]
                    forced += bool(values) and all(values)
                    if values:
                        crosses += F(sum(values),len(values))
                    if corners == MIXED_CORNERS and options:
                        assert any(truth(u,seed)==truth(v,seed) for u,v in options)
                if corners == ODD_CORNERS:
                    assert forced==1 and crosses/4==F(1,2)
                else:
                    assert crosses/6 >= F(1,3)
                checks += 1
    alpha,degree = F(1,512),6144
    assert degree*F(3,4)*alpha*(1-alpha)>8
    assert F(1,8)-F(1,128)-3*alpha==F(57,512)>F(3,32)
    return checks


def repeated_rounds():
    checks = 0
    for k in (1,2):
        rows = loose_packet_tree(k,MIXED_CORNERS)
        masks = literal_masks(rows)
        blocks = [rows[6*i:6*i+6] for i in range(k)]
        words = range(1<<(2*k+1))
        transitions = {}
        for seed in words:
            row = Counter()
            for cases in product(*(local_options(block,seed) for block in blocks)):
                pairs = sum((case[1] for case in cases),())
                target = repair_equality_tree(k,seed,pairs)
                problem = ComponentRepair(rows,seed,pairs)
                assert loss(masks,target) == problem.minimum()[0]
                assert all((mask&(seed^target)) in (0,mask) for mask in problem.masks)
                row[target] += prod(case[2] for case in cases)
            transitions[seed] = row
        mass = Counter({x:F(1,len(words)) for x in words})
        for t in range(1,7):
            new = Counter()
            for x, value in mass.items():
                for y, probability in transitions[x].items():
                    new[y] += value*probability
            mass = new
            costs = Counter()
            for x, value in mass.items():
                costs[loss(masks,x)] += value
            p = F(3,4)*F(15,16)**t
            assert all(costs[j]==comb(k,j)*p**j*(1-p)**(k-j) for j in range(k+1))
            checks += 1
    assert F(3,4)*F(15,16)**4 > F(9,16) > F(3,4)*F(15,16)**5
    return checks


def exact_reachability():
    rows = ((1,-2,3),(-1,3,4),(1,2,-4))
    checks = 0
    for seed in range(16):
        masses = Counter()
        for parts, pairs, weight in local_options(rows,seed):
            problem = ComponentRepair(rows,seed,pairs)
            for f in range(1<<len(parts)):
                masses[problem.lift(f)] += weight
        for target in range(16):
            eligible = all(not opposed_pairs(row,seed) or opposed_pairs(row,target) for row in rows)
            assert (masses[target]>0) == eligible
            assert reach_probability(rows,seed,target) == masses[target]
            checks += 1
    return checks


def agreement_bias():
    rows = loose_packet_tree(1,MIXED_CORNERS)
    checks = 0
    for seed in (1,2,3,4,5,6):
        for weight in (F(1,4), F(1,2), F(2,3), F(3,4), F(1)):
            options = [opposed_pairs(row,seed) or (None,) for row in rows]
            perfect = F(0)
            for pairs in product(*options):
                chance = prod(weight if truth(pair[0],seed) == truth(pair[1],seed) else 1-weight
                              for pair in pairs if pair is not None)
                if ComponentRepair(rows,seed,pairs).minimum()[0] == 0:
                    perfect += chance
            assert perfect == weight**4
            checks += 1
    return checks


def suites_and_tails():
    rng = Random(1641)
    printed = words = 0
    for k in range(1,7):
        for kind in (ODD_CORNERS,MIXED_CORNERS,None):
            rows = bridged_parity_packets(k) if kind is None else loose_packet_tree(k,kind)
            bits = max(abs(v) for row in rows for v in row)
            seed = rng.randrange(1<<bits)
            choices = choose_pairs(rows,seed,rng)
            problem = ComponentRepair(rows,seed,choices)
            optimum, word = problem.minimum()
            assert loss(literal_masks(rows),word)==optimum
            if kind == MIXED_CORNERS:
                smart = []
                for row in rows:
                    options = opposed_pairs(row,seed)
                    smart.append(next((p for p in options if truth(p[0],seed)==truth(p[1],seed)),None))
                result = ComponentRepair(rows,seed,smart)
                assert all((seed&mask) in (0,mask) for mask in result.masks)
                flips = sum(1<<i for i,mask in enumerate(result.masks) if seed&mask)
                assert result.lift(flips)==0
            if kind is None:
                assert loss(literal_masks(rows),bridge_majority_word(k,seed,choices))==optimum
            for decorated in (False,True):
                printed += realize_source_word(rows,word,decorated)
            words += 1
    k = 256
    parity = sum(F(comb(k,j),2**k) for j in range(k+1) if 8*min(j,k-j)<3*k)
    equal = sum(F(comb(k,j)*45**j*19**(k-j),64**k) for j in range(k+1) if 16*j<9*k)
    bridge_fail = sum(F(comb(k-1,j)*3**(k-1-j),4**(k-1)) for j in range(k)
                      if 32*j>=3*(5*k-1))
    weights = bridge_optimum_weights(64)
    assert sum(weights)==2**64*4**63
    finite_rate = F(sum(i*w for i,w in enumerate(weights)),64*sum(weights))
    assert abs(float(finite_rate)-(1-sqrt(3/5))/2) < .003
    return words,printed,float(parity),float(equal),float(bridge_fail),float(finite_rate)


if __name__ == "__main__":
    print("exact tree orientation laws and binary residual checks",exact_trees(),flush=True)
    print("literal bridge optima and exact cost bins",finite_bridges(),flush=True)
    print("seed and cut sign-frame comparisons",crossing_frames(),flush=True)
    print("exact uniform-pair target reachabilities and repeated-round optima",
          exact_reachability(),repeated_rounds(),flush=True)
    print("signed edge-preference controls on mixed equality packets",agreement_bias(),flush=True)
    print("reported words, native rows, two k=256 passing probabilities, bridge failure upper bound,"
          " k=64 bridge minimum density",suites_and_tails(),flush=True)
