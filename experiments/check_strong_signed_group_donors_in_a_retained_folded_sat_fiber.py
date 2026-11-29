"""A retained-matrix test for a conditional fair polarization bit at original dose."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import prod

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_consecutive_fills_on_the_shared_scope_folded_sat_family import entropy_deficit, log_upper
from check_first_polarization_on_common_triple_sat_scopes import make_coherent
from check_full_conditional_polarization_at_a_retained_folded_sat_core import echelon, kernel_basis
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_two_word_flux_at_folded_sat_polarization import log_bounds
from first_polarized_fill_on_received_folded_socket_marks import moments, score_at_stop
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import marked_slots


def interval_test():
    mesh = 4000
    log2 = log_bounds(F(2))[1]
    @lru_cache(maxsize=None)
    def count(v):
        return log2-entropy_deficit(v,F(1))
    intervals = [40,60,100,150,200,700,750,780,800,810,812,814,816,818,820,822,824,826,828,829,830]
    bounds = [F(-10)]*(len(intervals)-1)
    signed = F(-10)
    cases = 0
    for i in range(4030):
        low,high = F(i,mesh),F(i+1,mesh)
        if low>1+F(71,10000):
            break
        for j,(first,last) in enumerate(zip(intervals,intervals[1:])):
            start,end = F(first,1000),min(high,F(last,1000))
            if start>end:
                continue
            v = max(start,low-F(71,10000))
            qt = max(start**2+(high-start)**2,end**2+(high-end)**2)
            chance = min(F(1),(1+qt)/2+F(1232,100000))
            price = count(v)+F(1195,1000)*log_upper(chance)
            bounds[j] = max(bounds[j],price)
            cases += 1
        if high>=F(83,100):
            t = high-F(83,100)
            chance = min(F(1),(1+F(69,100)+t*t)/2+F(1232,100000))
            v = max(F(83,100),low-F(71,10000))
            signed = max(signed,count(v)+F(1195,1000)*log_upper(chance))
            cases += 1
    assert max(bounds)<-F(1,1000) and signed<-F(1,1000)
    # At p >= .22, even .06 total errors on the slope-zero types give s > .04.
    p = F(22,100)
    assert p*(1-2*F(6,100)/p)**2 > F(4,100)
    assert (F(107,1000)-F(6,100))**2 > F(4,100)*p/4
    assert 2*F(107,1000)*(1-F(107,1000)) < F(192,1000)
    assert (1-F(71,10000))/2-F(85,1000) > F(411,1000)
    assert (1-2*(F(85,1000)+F(18,100)))**2>F(4,100)
    native = F(5464125,917504)*(1-F(6899,10000))/2+F(1,10000)
    assert native<F(925,1000)
    return cases,float(max(bounds)),float(signed),float(native)


def group_moment(word, blocks):
    total = sum(block.bit_count() for block in blocks)
    value = F(0)
    for block in blocks:
        size = block.bit_count()
        excess = size - 2*(word & block).bit_count()
        value += F(excess**2, size)
    return value / total


def group_functional(old, kernel, blocks):
    mask = 0
    n = sum(block.bit_count() for block in blocks)
    for i, direction in enumerate(kernel):
        minority = 0
        for block in blocks:
            ones = (block & direction).bit_count()
            minority += min(ones,block.bit_count()-ones)
        unsigned_bit = 5*minority > n
        assert unsigned_bit == (group_moment(old ^ direction, blocks)>F(83,100))
        if unsigned_bit:
            mask |= 1 << i
    return mask


def retained_pair_disagreement(kernel, blocks):
    total = sum(block.bit_count() for block in blocks)
    value = F(0)
    for block in blocks:
        size = block.bit_count()
        counts = Counter()
        remaining = block
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            signature = sum(1<<i for i,g in enumerate(kernel) if g & bit)
            counts[signature] += 1
        value += F(size**2-sum(n*n for n in counts.values()), 2*size)
    return value/total


def coset_bounds(word, directions, blocks):
    """Bound the whole coset by collecting the exact linear sign at each site."""
    total = sum(block.bit_count() for block in blocks)
    lo = hi = F(0)
    for block in blocks:
        size = block.bit_count()
        signed = Counter()
        remaining = block
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            signature = sum(1<<i for i,g in enumerate(directions) if g & bit)
            signed[signature] += -1 if word & bit else 1
        amplitudes = list(map(abs,signed.values()))
        ceiling = sum(amplitudes)
        floor = max(0, 2*max(amplitudes)-ceiling)
        lo += F(floor**2, size)
        hi += F(ceiling**2, size)
    return lo/total, hi/total


def joint_case(seed, conditioned):
    lift = FoldedLift(seed)
    blocks = [((1<<lift.clones)-1)<<i for i in sorted(lift.offsets.values())]
    old = 0
    gauge = {}
    for typ,start in lift.offsets.items():
        positions = lift.rng.sample(range(lift.clones),lift.clones//2)
        old |= sum(1<<(start+i) for i in positions)
        gauge[typ] = lift.rng.randrange(2)
    assert not moments(lift,old)[0]
    # Use a named gauge to avoid making the good class the all-zero word.
    original = lift.frames
    lift.frames = [tuple(-v if gauge[abs(v)] else v for v in f) for f in original]
    honest = sum(((1<<lift.clones)-1)<<lift.offsets[v] for v in lift.types if gauge[v])
    # A gauge changes literal signs. Relabel the corresponding signed socket pools.
    lift.decks = {(v, bool(neg ^ gauge[v])): deck for (v, neg), deck in lift.decks.items()}
    seen = set()
    kept = []
    closed = 0
    for j in open_positions(lift.pivots,PENALTY,lift.rng):
        frame = original[j//lift.copies]
        slots = marked_slots(j)
        if conditioned and sum(frame[i]<0 for i in slots)%2==0:
            closed += 1
            continue
        seen.add(j)
        m,b = lift.equation(j,j%225)
        if conditioned:
            assert (honest&m).bit_count()%2==b
        if (old&m).bit_count()%2==b:
            kept.append(m)
    kernel = kernel_basis(kept,lift.names)
    mask = group_functional(old,kernel,blocks)
    disagreement = retained_pair_disagreement(kernel,blocks)
    assert (disagreement>F(1,5)) == bool(mask)
    if not mask:
        lo, hi = coset_bounds(old,kernel,blocks)
        return len(kept),len(kernel),lo,hi,disagreement
    pivot = (mask & -mask).bit_length()-1
    high = kernel[pivot]
    low_directions = [g^high if mask>>i & 1 else g
                      for i,g in enumerate(kernel) if i!=pivot]
    w = old ^ high
    low_bounds = coset_bounds(old,low_directions,blocks)
    high_bounds = coset_bounds(w,low_directions,blocks)
    assert all(not ((old^w)&m).bit_count()%2 for m in kept)
    weights = Counter()
    for block,frame in enumerate(lift.frames):
        for addr in range(225):
            lits = [frame[i] for i in marked_slots(addr)]
            count = lift.copies//225+int((addr-block*lift.copies)%225<lift.copies%225)
            sign = 1 if sum(v<0 for v in lits)%2 else -1
            weights[tuple(sorted(map(abs,lits)))] += count*sign
    terms = [(weight,sites) for sites,weight in weights.items()]
    means = {t:F(lift.clones-2*((w>>lift.offsets[t])&((1<<lift.clones)-1)).bit_count(),
                 lift.clones) for t in lift.types}
    before = sum(weight*prod(means[v] for v in sites) for weight,sites in terms)/lift.pivots
    assert before>F(69,100)
    rounded = make_coherent(terms,means)
    raw = sum(((1<<lift.clones)-1)<<lift.offsets[t] for t in lift.types if rounded[t]<0)
    scores,private = score_at_stop(lift,raw,seen,901113+seed)
    assert max(scores)*1000<925*lift.pivots
    return (len(kept),closed,len(kernel),mask.bit_count(),low_bounds[1],high_bounds[0],
            float(before),scores,private,disagreement)


def coupled_groups():
    # Four groups read a, b, a+b and zero, on one common affine coefficient word.
    n = 64
    base = (1 << (n//2))-1
    whole = (1 << n)-1
    rotations = [0,9,17,29]
    locals_ = [((base<<shift)|(base>>(n-shift))) & whole for shift in rotations]
    old = sum(word << (i*n) for i,word in enumerate(locals_))
    a = locals_[0] | (locals_[2] << (2*n))
    b = (locals_[1] << n) | (locals_[2] << (2*n))
    generators = [a,b]+[1<<(i*n+2) for i in range(4)]+[whole << (i*n) for i in range(4)]
    blocks = [[whole << (i*n)] for i in range(4)]
    # Scramble the basis. The physical group labels must transform with it.
    generators[0] ^= generators[4] ^ generators[1]
    generators[5] ^= generators[0]
    masks = [group_functional(old,generators,group) for group in blocks]
    rank = len(echelon(masks))
    assert rank==2 and masks[2]==masks[0]^masks[1] and masks[3]==0
    counts = Counter()
    for coefficients in range(1<<len(generators)):
        word = old
        for i,g in enumerate(generators):
            if coefficients>>i & 1:
                word ^= g
        pattern = tuple((mask & coefficients).bit_count()%2 for mask in masks)
        for bit,group in zip(pattern,blocks):
            s = group_moment(word,group)
            assert s>F(83,100) if bit else s<F(4,100)
        counts[pattern] += 1
    assert len(counts)==1<<rank and len(set(counts.values()))==1
    for mask,group in zip(masks,blocks):
        total = F(0)
        block = group[0]
        for coefficients in range(1<<len(generators)):
            change = 0
            for i,g in enumerate(generators):
                if coefficients>>i & 1:
                    change ^= g
            p = F((change & block).bit_count(),n)
            total += 2*p*(1-p)
        expectation = retained_pair_disagreement(generators,group)
        assert expectation == total/(1<<len(generators))
        assert (expectation>F(1,5)) == bool(mask)
    return len(generators),rank,dict(counts)


if __name__ == "__main__":
    print("group shells, unsigned and signed log prices, true donor loss bound",interval_test(),flush=True)
    print("coupled group decisions and exact multiplicities",coupled_groups(),flush=True)
    yes = joint_case(8719,True)
    no = joint_case(8719,False)
    print("conditioned prototype with a donor",yes,flush=True)
    print("ordinary prototype without a donor",no,flush=True)
    assert yes[4]<F(4,100) and yes[5]>F(83,100)
    assert len(no)==5 and no[3]<F(4,100)
