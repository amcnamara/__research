"""Conditional modal blocker counts, first-window rates, and an original-degree quartet."""

from collections import Counter, defaultdict
from fractions import Fraction as F

import numpy as np

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_honest_error_erasures_at_an_actual_folded_sat_update import phase_classes
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_two_word_flux_at_folded_sat_polarization import log_bounds
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import marked_slots


def constants():
    e = F(1,2**40)
    row_tv = e + 5*e/(1-e)+2*e
    perturbation = 2*(5*row_tv+F(6,2**42)+4*e)
    assert perturbation<F(1,10**10)
    beta = -log_bounds(PENALTY)[0]
    local_honest = 2*perturbation+F(2,2**49)
    assert F(DEGREE,60)*beta*local_honest < F(1,10**8)
    assert 4*F(DEGREE,60)*local_honest<F(4,100000)
    losses = (F(2,100)+F(5,1000)+F(17,100)/F(44,100)+
              F(1,20000)/F(8,100)**2+3*F(17,100)/F(99,100))
    assert 1-losses>F(65,1000)
    assert (F(56,100)-(1+F(8,100))/2)>=F(2,100)
    minimum = (F(1,200)-F(1,10**6))/2
    assert minimum>F(24,10000)
    assert F(1,2500)-F(1,20000)-F(1,10**6)>F(34,10**5)
    high = F(12,100)
    full_advantage = high*F(69,100)-(1-high)*(F(4,100)**2+F(1,10**6))-F(1,10**6)
    assert full_advantage > F(8,100) and (F(1,2)-high)/(1-high)>F(43,100)
    return float(local_honest),float(1-losses),float(minimum**4)


def paired_prototype(seed):
    lift = FoldedLift(seed)
    x = 0
    for start in lift.offsets.values():
        for i in lift.rng.sample(range(lift.clones),lift.clones//2):
            x |= 1<<(start+i)
    p1 = 120*F(1208,1000)/DEGREE
    inventory = defaultdict(Counter)
    strata = {}
    for block,frame in enumerate(lift.frames):
        for addr in range(225):
            literals = [frame[s] for s in marked_slots(addr)]
            types = tuple(sorted(map(abs,literals)))
            target = 1-sum(v<0 for v in literals)%2
            number = lift.copies//225+int((addr-block*lift.copies)%225<lift.copies%225)
            inventory[types][target] += number
            strata[block,addr] = types,target,number
    quartet, = [q for q,counts in inventory.items() if len(counts)==2]
    good,known = [],defaultdict(list)
    for j in open_positions(lift.pivots,1-p1,lift.rng):
        block,addr = j//lift.copies,j%225
        q,target,_ = strata[block,addr]
        if target:
            continue
        row,b = lift.equation(j,addr)
        assert b==0
        if (row & x).bit_count()%2==0:
            good.append(row)
        if q==quartet:
            known[block,addr].append([lift.queried[j,s] for s in marked_slots(addr)])
    small,bounds = phase_classes(lift,x,good)
    assert len(small)<63
    signature = np.array([sum(1<<i for i,g in enumerate(small) if (g>>j)&1)
                          for j in range(lift.names)],dtype=np.uint64)
    old = np.array([(x>>j)&1 for j in range(lift.names)],dtype=np.int8)
    modes = {}
    for typ in quartet:
        start = lift.offsets[typ]
        modes[typ] = Counter(map(int,signature[start:start+lift.clones])).most_common(1)[0][0]
    stocks = {key:np.array([deck.per_clone-deck.drawn[j] for j in range(lift.clones)],
                           dtype=np.int64) for key,deck in lift.decks.items()}
    rng = np.random.default_rng(seed+8119)
    counts = Counter()
    for (block,addr),(q,target,size) in strata.items():
        if q!=quartet:
            continue
        prefix = known[block,addr]
        raw = np.empty((size,4),dtype=np.int16)
        if prefix:
            raw[:len(prefix)] = prefix
        modal = np.ones(size,dtype=bool)
        for i,s in enumerate(marked_slots(addr)):
            lit = lift.frames[block][s]
            left = stocks[abs(lit),lit<0]
            pick = rng.multivariate_hypergeometric(left,size-len(prefix),method="marginals")
            left -= pick
            raw[len(prefix):,i] = lift.offsets[abs(lit)]+rng.permutation(
                np.repeat(np.arange(lift.clones,dtype=np.int16),pick))
            modal &= signature[raw[:,i]]==modes[abs(lit)]
        eligible = old[raw].sum(axis=1)%2==target
        active = modal & eligible
        residual = np.bitwise_xor.reduce(signature[raw],axis=1)
        expected = 0
        for typ in quartet:
            expected ^= modes[typ]
        assert np.all(residual[active]==expected)
        counts[target] += int(active.sum())
        counts["early"] += int(active[:len(prefix)].sum())
    assert counts[0]>1000 and counts[1]>1000
    if counts["early"]:
        assert expected==0
    return len(good),len(small),tuple(inventory[quartet][i] for i in range(2)),dict(counts),bounds


def physical_pairs():
    rng = np.random.default_rng(154029)
    total = separated = 0
    for dimension in range(1,8):
        for run in range(20):
            modes = list(map(int,rng.integers(0,1<<dimension,size=4)))
            changed = modes.copy()
            changed[0] ^= 1
            for old in (16,32,64,128,241):
                # Disjoint named copies of four types, with a good even and an erroneous odd row.
                if (old&15).bit_count()%2 or (old&240).bit_count()%2!=1:
                    continue
                mixed_high = False
                for z in range(1<<dimension):
                    same = sum(((mode&z).bit_count()%2)<<i for i,mode in enumerate(modes+modes))
                    other = sum(((mode&z).bit_count()%2)<<i for i,mode in enumerate(modes+changed))
                    eligible = lambda w:(w&15).bit_count()%2==0 and (w&240).bit_count()%2==1
                    assert not eligible(same)
                    assert eligible(old^same) == ((same&15).bit_count()%2==0)
                    mixed_high |= eligible(other)
                    total += 1
                separated += mixed_high
    assert separated>100
    return total,separated


if __name__=="__main__":
    print("honest error fraction, usable translation mass and raw four-site probability",constants(),flush=True)
    print("conditional paired modes with and without a nonzero common restriction",physical_pairs(),flush=True)
    for seed in (8719,3491,2680):
        print("paired original-degree bank",seed,paired_prototype(seed),flush=True)
