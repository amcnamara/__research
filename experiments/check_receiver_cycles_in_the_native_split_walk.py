"""Literal completions, independent edge distributions and native hitting-clock constants."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from receiver_cycles_in_the_native_split_walk import (
    continuous_curve, core_laws, expected_minimum, homogeneous_bounds, minimum_extension,
    one_core_groups, receiving_cycles, selected_sites, spectrum, unmarked_moment, unmarked_probabilities)
from repairing_printed_failed_clauses import failed
from surviving_q_outlets_in_the_split_walk import comparison_rows
from two_incoming_sources_on_the_split_expander import SCALE
from walking_after_mandatory_occurrence_splitting import SplitRows


def lane_loss(word, missing):
    desc = sum((word>>i)&1 and not ((word>>((i+1)%6))&1) for i in range(6))
    return desc+((word>>4)&missing).bit_count()


def literal_minima():
    masks = native_rows = assignments = 0
    local = {}
    for lower,missing in product(range(64),range(4)):
        costs = [lane_loss(x,missing) for x in range(64) if (x&lower)==lower]
        masks += len(costs)
        expected = missing.bit_count() if lower else 0
        if missing==3 and 0<lower<16:
            expected = 1
        assert expected == min(costs)
        local[lower,missing] = expected
    rng = Random(9312584)
    for k in (4,7,15):
        arcs = oriented_graph(k,rng)
        model = SplitRows(frontend(k,arcs))
        left, right = dict(arcs[2*k:3*k]),dict(arcs[3*k:])
        cycles = receiving_cycles(k,arcs)
        assert sorted(q for cycle in cycles for q in cycle)==list(range(k,2*k))
        degrees = Counter(abs(v) for row in model.printed for v in row)
        assert all(degrees[i]==5 for i in range(1,model.clones+1))
        for t in range(160):
            support = (0,0,0,1,5,15,0,48,49,63)
            pairs = {q:tuple(rng.choice(support)+64*rng.choice((0,0,0,1,2,3)) for _ in range(2))
                     for q in left}
            witness,score = minimum_extension(k,arcs,model,pairs)
            for j in range(model.clones,model.sites):
                witness[j] = rng.randrange(2)
            assert score==sum(failed(row,witness) for row in model.printed)
            for q,pair in pairs.items():
                for lane,state in enumerate(pair):
                    fiber = model.fibers[2*q+1+lane]
                    observed = sum(witness[i-1]<<j for j,i in enumerate(fiber))
                    assert (observed & state & 63)==(state & 63)
                    for bit,p,slot in ((64,left[q],3+lane),(128,right[q],5+lane)):
                        if state&bit:
                            assert any(witness[model.fibers[2*p+h][slot]-1] for h in (1,2))
            if k<15:
                costs = []
                for aset in range(1<<k):
                    cost = aset.bit_count()
                    for q,pair in pairs.items():
                        miss = (1-((aset>>left[q])&1)) + 2*(1-((aset>>right[q])&1))
                        if miss & ((pair[0]|pair[1])>>6):
                            break
                        cost += sum(local[state&63,miss] for state in pair)
                    else:
                        costs.append(cost)
                assert min(costs)==score
            native_rows += len(model.printed)
            assignments += 1
    return masks,assignments,native_rows


def value_on_cycle(states):
    n = len(states)
    cycle = tuple(range(n))
    active = selected_sites(cycle,states)
    value = len(active)
    for i,pair in enumerate(states):
        miss = int(i not in active)+int((i+1)%n not in active)
        for s in pair:
            w = s&63
            value += min(miss,1) if 0<w<16 else miss*bool(w)
    return value


def mean_controls():
    rng = Random(43278)
    tested = 0
    # Heterogeneous, independent donor pairs with biased integer atom weights.
    for n in (2,3,4):
        cycle = tuple(range(n))
        for trial in range(8):
            options,probs = [],{}
            for q in cycle:
                laws = []
                for lane in range(2):
                    support = rng.sample([0,1,3,16,48,64,128,65,194],2)
                    weight = rng.randrange(1,4)
                    laws.append({support[0]:F(weight,4),support[1]:F(4-weight,4)})
                probs[q] = unmarked_probabilities(*[[d.get(i,0) for i in range(256)] for d in laws])
                options.append([((x,y),a*b) for x,a in laws[0].items() for y,b in laws[1].items()])
            mean = moment = 0
            z = F(5,4)
            for data in product(*options):
                mass = 1
                for _,p in data:
                    mass *= p
                minimum = value_on_cycle([pair for pair,_ in data])
                mean += mass*minimum
                moment += mass*z**(n-minimum)
                tested += 1
            assert mean==expected_minimum([cycle],probs)
            assert moment==unmarked_moment([cycle],probs,z)
    return tested


def shadow_events(state):
    w = state&63
    values = []
    for i in range(6):
        j = (i+1)%6
        descent = (w>>i)&1 and not ((w>>j)&1)
        values.extend((state^(1<<i),state^(1<<j)) if descent else (state,state))
    for lane in range(2):
        bit = 1<<(lane+4)
        shield = 64<<lane
        open_tail = bool(w&bit) and not bool(state&shield)
        values.extend((state^bit if open_tail else state,
                       state|shield if open_tail else state,state|shield if open_tail else state,
                       state & ~shield))
    return values


def spectral_checks():
    rows = comparison_rows()
    updates = [shadow_events(i) for i in range(256)]
    count = 0
    for i in range(256):
        assert Counter(j for j in updates[i] if j!=i)=={j:w for j,w in rows[i] if j!=i}
        for bit in range(8):
            j = i | (1<<bit)
            if i==j:
                continue
            assert all((a&b)==a for a,b in zip(updates[i],updates[j]))
            count += len(updates[i])
    # Every nonempty state reaches the same maximal core before emptying.
    can = {255}
    while True:
        new = can | {i for i in range(256) if i%64 and any(j in can and w for j,w in rows[i])}
        if can==new:
            break
        can = new
    rates,_,lo,hi = spectrum()
    assert len(can)==252 and len(rates)==24
    assert F(46050430053,10**9) < 1/hi <= 1/lo < F(46050430054,10**9)
    return count,len(rates),float(1/hi),float(1/lo)


def thresholds():
    bins = [F(1)]*48
    nongon = F(1)
    last = F(1)
    count = 0
    for t,low,high in continuous_curve():
        j = int(t)
        if j<45:
            bins[j] = min(bins[j],*(homogeneous_bounds(high,n) for n in (2,None)))
        if j<47:
            nongon = min(nongon,*(homogeneous_bounds(high,n) for n in (3,None)))
        if t==F(48*128-1,128):
            last = max(homogeneous_bounds(low,n) for n in (2,None))
        count += 1
    # Erasing all evidence at one of k/10000 exceptional sites costs at most two.
    assert min(bins[:45]) > F(50068,100000) and nongon > F(5019,10000)
    assert last < F(4989,10000)
    integral = bins[1]/4+sum(bins[2:45])
    assert integral > F(3191,100)
    return count,float(min(bins[:45])),float(nongon),float(last),float(integral)


def clock_forty_tail():
    for state in core_laws(40,32):
        pass
    missing = SCALE-sum(state)
    low = [F(i,SCALE) for i in one_core_groups(state)]
    high = [F(i+missing,SCALE) for i in one_core_groups(state)]
    left,right,neither,h = high
    r_min,r_max = 2*low[2]*low[3],2*neither*h
    z = F(9,8)
    a = r_max+right**2+(z-1)*neither**2
    b = 1-r_min-low[1]**2+(z-1)*(left**2-low[2]**2)
    c,d = right**2,1-low[1]**2
    determinant = a*d-b*c
    def characteristic(x):
        return x*x-(a+d)*x+determinant
    q = F(1718,10000)
    p = F(10547,10000)
    assert determinant>0 and characteristic(q)<0 and q<(a+d)/2<p and characteristic(p)>0
    upper = F(1058,1000)
    assert p**2+q**2-r_min**2 < upper**2 and p**3+q**3 < upper**3
    # 4998/10000 = 2499/5000. Use an integer comparison for the Chernoff exponent.
    assert upper**5000 < F(998,1000)**5000*z**2499
    return float(r_min),float(upper)


if __name__ == "__main__":
    print("Local mask extensions, native witnesses and printed scores",literal_minima(),flush=True)
    print("Independent weighted pair lists",mean_controls(),flush=True)
    print("Marked ordered comparisons and native spectral lifetime",spectral_checks(),flush=True)
    print("Continuous intervals, all-cycle and long-cycle floors, last upper, integral",thresholds(),flush=True)
    print("Clock 40 weak-edge probability floor and norm bound",clock_forty_tail(),flush=True)
