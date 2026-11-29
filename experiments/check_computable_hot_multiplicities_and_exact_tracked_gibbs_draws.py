"""Exact hot and tilted laws for a computed signing-dependent loss cutoff."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import log, sqrt
from random import Random

from efficient_site_priors_at_a_sampled_thermal_loss_floor import (
    StratifiedLossFloor, block_floor, canonical_sign, draw_thermal_sites, output,
    pilot_level, prepare_tracked_floor, projection_generators, visible_span,
)
from synthesizing_pauli_clause_updates import parity


def cells(count):
    rows = []
    for c in range(count):
        coords = [0] + [1 << (3*c+j) for j in range(3)]
        rows.extend(a^b for a,b in combinations(coords,2))
    slopes = [sum(sum(parity(v&s)<<(3*i+v-1) for v in (1,2,3)) for i in range(count))
              for s in (1,2)]
    return tuple(rows), slopes


def projection_checks():
    rng = Random(943912)
    n = 15
    forms = [1<<j for j in range(n)] + [7,13,25]
    checks = 0
    for width in (1,2):
        gens = projection_generators(forms,n,width,rng)
        for full in combinations(forms,width):
            seen = visible_span(full,gens)
            actual = visible_span(full,[1<<i for i in range(n)])
            assert seen == actual
            checks += 1
    return checks


def exact_two_window_model():
    n = 10
    sites = [1<<j for j in range(n)]
    rows = sites + [sites[0]^sites[9], sites[3]^sites[7], sites[4]^sites[7]]
    generators = [sum(((j+1)>>i&1)<<j for j in range(n)) for i in range(4)]
    block = visible_span(rows,generators)
    code = [output(rows,x) for x in range(1<<n)]
    floors = [block_floor(e,block) for e in code]
    candidates = sorted(set(floors))
    floor = next(v for v in candidates if 0 < 2*sum(q<v for q in floors) <= len(code))
    model = StratifiedLossFloor(rows,n,0,block,floor,1<<n,Random(14))
    weights = [model.density(e) for e in code]
    assert min(weights) == 0 and max(weights) == 2
    checks = 0
    for a,b in combinations(sites+rows,2):
        hot,edited = Counter(),Counter()
        for x,mult in enumerate(weights):
            key = parity(a&x),parity(b&x)
            hot[key] += 1
            edited[key] += mult
        assert hot == edited
        checks += 1
    prepared,rate = prepare_tracked_floor(rows,n,0,1,F(1,8),F(1,20),Random(23))
    assert rate > 0 and sum(prepared.density(e) for e in code) == len(code)
    return floor,checks


def exact_models():
    rng = Random(98342)
    n = 12
    rows, slopes = cells(4)
    m, size = len(rows), 1<<n
    code = [output(rows,x) for x in range(size)]
    block = visible_span(rows,slopes)
    assert len(set(code)) == size and len(block) == 4
    level = pilot_level(rows,n,0,block,2,Random(99))
    assert level == 7
    for g in (0,19,912,2600):
        assert canonical_sign(rows,n,code[g]) == 0
        assert pilot_level(rows,n,code[g],block,2,Random(99)) == level
    models = []
    bucket_counts = []
    for target_size in (64,2048):
        model = StratifiedLossFloor(rows,n,0,block,level,target_size,Random(734))
        weights = {e:model.density(e) for e in code}
        removed = sum(v == 0 for v in weights.values())//len(block)
        assert all(weights[e] == weights[e^v] for e in code for v in block)
        for b in range(model.block_count):
            parts = model.weights_in_block(b)
            assert sum(parts) == model.size
            for j in range(model.size):
                rep = model.representative(b,j)
                assert model.location(rep) == (b,j)
                assert (parts[j] == 0) == (block_floor(rep,block) < level)
        models.append(weights)
        bucket_counts.append((model.block_count,model.size))
    results = []
    for d in models:
        assert sum(d.values()) == size
        for observable in [1<<i for i in range(n)]+list(rows):
            assert sum(d[e] for x,e in enumerate(code) if parity(x&observable)) == size//2
        assert min(e.bit_count() for e in code if d[e]) == level
        floor_words = sum(e.bit_count()==level and d[e]>0 for e in code)
        p = F(floor_words,size)
        assert p >= F(sum(block_floor(e,block)==level for e in code),size*len(block))
        reports = []
        for w in (F(1),F(3,7),F(1,256),F(1,1024)):
            weighted = [d[e]*w**(e.bit_count()-level) if d[e] else F(0) for e in code]
            total = sum(weighted)
            assert total >= floor_words and total <= size*max(d.values())
            risk = sum(v*e.bit_count() for v,e in zip(weighted,code,strict=True))/(m*total)
            assert risk >= F(level,m)
            local = [sum(v for v,e in zip(weighted,code,strict=True) if (e>>i)&1)/total for i in range(m)]
            entropy = sum(float(v/total)*log(float(size*v/total)) for v in weighted if v)
            # On the three quotient sites of each K4, each site appears in three rows.
            assert sum(abs(float(b)-.5) for b in local)/m <= sqrt(max(0,3*entropy)/(2*m))+1e-11
            budgets = []
            for _ in range(20):
                draw = draw_thermal_sites(rows,n,0,level,d.__getitem__,max(d.values()),w,rng,20000)
                assert draw is not None
                word, e, attempts = draw
                assert e == code[word] and d[e]>0
                budgets.append(attempts)
            reports.append((float(w),float(risk),sum(budgets)/len(budgets)))
        results.append((max(d.values()),float(p),reports))
    true_f = -log(sum(256.0**(-e.bit_count()) for e in code)/size)/(m*log(256))
    assert true_f < .063 and min(sum(d[e]*256.0**(level-e.bit_count()) for e in code)/size for d in models)>0
    # Expose an actual hot site-flip imbalance, which the candidate's own reweighting does not repair.
    asymmetric = sum(weights[e] != weights[e^code[1<<j]] for e in code for j in range(n))
    assert asymmetric > 0
    return level, removed, bucket_counts, true_f, results, asymmetric


def moment_and_pilot():
    # Exact order-statistic and atom bounds for every finite sample on one discrete law.
    probs = [F(1,32),F(3,32),F(8,32),F(20,32)]
    from itertools import product
    trials = 4
    counts = Counter()
    for labels in product(range(4),repeat=trials):
        mass = F(1)
        for k in labels:
            mass *= probs[k]
        counts[min(labels)] += mass
    for q in (F(1,8),F(1,4),F(1,2)):
        assert sum(v for k,v in counts.items() if sum(probs[:k])>q) <= (1-q)**trials
        assert sum(v for k,v in counts.items() if probs[k]<q) <= trials*len(probs)*q
    assert 2*(F(1,2)-F(1,8))**2*4 > 1
    return counts


if __name__ == "__main__":
    print("Certified named-window projections and order statistics",projection_checks(),moment_and_pilot(),flush=True)
    print("Raised floor and all exact named two-observable windows",exact_two_window_model(),flush=True)
    print("Popular floor, removed calibrated classes, true risk, exact draws and hot flip discrepancies",
          exact_models(),flush=True)
