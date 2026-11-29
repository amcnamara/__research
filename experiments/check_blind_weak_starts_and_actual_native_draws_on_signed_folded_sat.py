"""Blind quotient fit, signed error suppression, a true next sweep and both native scores."""

from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import accumulate, combinations, product
from random import Random

import numpy as np

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_adjacent_pivot_pairs_on_the_original_signed_socket_lift import paired_observations
from check_full_conditional_polarization_at_a_retained_folded_sat_core import kernel_basis
from check_honest_error_erasures_at_an_actual_folded_sat_update import phase_classes, residual_probability
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift, common_types
from check_noisy_typed_sweep_and_numbered_scores import scored_private
from check_sat_loss_at_five_row_junctions import print_native
from css_regular_recognition import linear_solve
from first_polarized_fill_on_received_folded_socket_marks import moments
from gaussian_witnesses_on_signed_ordinary_triples import loss as literal_loss
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from repeated_star_parities_in_the_signed_socket_lift import recover
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import bulk_native_orientations, marked_slots
from weak_starts_from_the_signed_pivot_pair_quotient import (
    acquire_reference, balanced_start, draw_error_kernel, minimum_coherent_word, numbered_native_sweep,
    smallest_connector_types,
)


class FrameInventory(FoldedLift):
    """A lazy full-degree socket print, with either original or rare opposed frames."""

    def __init__(self, seed, rare):
        super().__init__(seed)
        if rare:
            self.frames = self.frames[2:] + self.frames[:2]
            counts = [2, 2, self.pivots//2-2, self.pivots//2-2]
        else:
            counts = [self.copies]*4
        self.ends = list(accumulate(counts))

    def frame_at(self, j):
        return self.frames[bisect_right(self.ends, j)]

    def slot(self, j, s):
        key = j, s
        if key not in self.queried:
            lit = self.frame_at(j)[s]
            self.queried[key] = self.offsets[abs(lit)] + self.decks[abs(lit), lit<0].draw(self.rng)
        return self.queried[key]

    def equation(self, j, address):
        slots = marked_slots(address)
        return (sum(1<<self.slot(j, s) for s in slots),
                1^(sum(self.frame_at(j)[s]<0 for s in slots)%2))

    def strata(self):
        for b, (lo, hi) in enumerate(zip([0]+self.ends, self.ends)):
            for a in range(225):
                start = lo+(a-lo)%225
                if start<hi:
                    yield b, a, range(start, hi, 225)


def local_objectives():
    rng = Random(11073)
    cases = 0
    for n in range(4, 13):
        scopes = list(combinations(range(n), 4))
        for _ in range(8):
            weights = {scope: Counter({0: rng.randrange(12), 1: rng.randrange(12)})
                       for scope in rng.sample(scopes, min(n+2, len(scopes)))}
            _, optimum = minimum_coherent_word(weights, 2**n)
            literal = [(sum(1<<v for v in q), w) for q, w in weights.items()]
            assert optimum == min(sum(w[1^((m&x).bit_count()%2)] for m,w in literal)
                                  for x in range(1<<n))
            cases += 1
    blocks = [(3*i, 3*i+1, 3*i+2, 3*i+3) for i in range(75)]
    weights = {b: Counter({0: i+8, 1: i+3+(i%3)*5}) for i,b in enumerate(blocks)}
    _, best = minimum_coherent_word(weights, 16)
    assert best == sum(min(w.values()) for w in weights.values())
    assert minimum_coherent_word(weights, 15) is None
    return cases, len(blocks), best


def connector_fibers():
    def site(g, t, old):
        return 1<<(8*g+2*t+old)
    rows = []
    for g in range(4):
        for bits in product(range(2), repeat=4):
            if sum(bits)%2==0:
                rows.append(sum(site(g,t,b) for t,b in enumerate(bits)))
    shifted = []
    for g in range(3):
        row = sum(site(h,t,0) for h in (g,g+1) for t in (0,1))
        rows.append(row)
        shifted.append(row^site(g,0,0)^site(g,0,1)^site(g+1,0,0)^site(g+1,0,1))
    profiles = []
    for extra in ([],shifted):
        basis = kernel_basis(rows+extra,32)
        words = [0]
        for mask in basis:
            words.extend(w^mask for w in words[:])
        counts = Counter(tuple(int(all(((w>>(8*g+2*t))&3) in (0,3) for t in range(4)))
                               for g in range(4)) for w in words)
        assert len(set(counts.values()))==1
        profiles.append((len(words), len(counts), next(iter(counts.values()))))
    assert profiles[0][1]==16 and profiles[1][1]==2
    sizes = (3,3,20,21)
    labels = [(t,0) for t,n in enumerate(sizes) for _ in range(n)]
    assert smallest_connector_types(dict(enumerate(labels)),range(len(labels)))=={0,1}
    return profiles


def initializer_controls():
    class Bits:
        def __init__(self, value):
            self.value = value
        def getrandbits(self, width):
            return self.value
    checked = 0
    for n in range(4,9):
        masks = [15,15<<(n-4),9]
        for reference in (0,1,(1<<n)-2):
            draws = Counter(draw_error_kernel(reference,masks,n,Bits(tape)) for tape in range(1<<n))
            allowed = {x for x in range(1<<n) if all(((reference^x)&m).bit_count()%2==0 for m in masks)}
            assert set(draws)==allowed and len(set(draws.values()))==1
            checked += sum(draws.values())
    for n in range(1,16):
        coordinates = {i:(0,i%2) for i in range(n)}
        ref = {i:i%2 for i in coordinates}
        for count in range(n+1):
            x = balanced_start(coordinates,ref,set(range(count)))
            assert all(x[i]==ref[i] for i in range(count))
            imbalance = abs(sum(1-2*(x[i]^ref[i]) for i in ref))
            assert imbalance<=max(1,2*count-n)
            checked += 1
    return checked


def native_entry():
    rng = Random(44087)
    frames,_ = common_types()
    lift = SocketLift(frames,64,128,rng=rng,by_sign=True)
    rows = ordinary_rows(tuple(lift.materialize()))
    result = []
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        printed = [clause for block in blocks for clause in block]
        rng.shuffle(printed)
        draw = numbered_native_sweep(printed,Random(501),state_power=8)
        assert draw is not None and draw.reference_errors<=len(rows)//30
        assert tuple(literal_loss(printed,w) for w in draw.native_words)==draw.native_costs
        result.append((len(printed),draw.reference_errors,draw.measured_errors,draw.native_costs))
    assert result[0][1:]==result[1][1:]
    return result


def signal_rows(lift, names, gauge, seen):
    """Give the fitter signed physical representatives of the full collapsed stratum counts."""
    records, indices = [], []
    for b, a, positions in lift.strata():
        j = positions.start
        seen.add(j)
        sites = [lift.slot(j, s) for s in marked_slots(a)]
        _, target = lift.equation(j, a)
        received = target^(sum(gauge[i] for i in sites)%2)
        records.append((tuple(names[i] for i in sites), received, len(positions)))
        indices.append((b, a, positions))
    return records, indices


def cover_missed(lift, coordinates, reference, records, indices, names, seen):
    by_type = defaultdict(set)
    for v in names:
        by_type[coordinates[v][0]].add(v)
    covered, wrong = set(), set()
    for (sites, target, _), (block, address, positions) in zip(records, indices):
        if sum(reference[i] for i in sites)%2 == target:
            continue
        wrong.add((block, address))
        possible = set.union(*(by_type[coordinates[v][0]] for v in sites))
        for j in positions:
            if possible <= covered:
                break
            seen.add(j)
            covered.update(names[lift.slot(j, s)] for s in marked_slots(address))
    return covered, wrong


def complete_scores(lift, seen, old, after, strong_basis, wrong, seed):
    """Deal every errored quartet once; retain its exact bit counts in both native scores."""
    rng = np.random.default_rng(seed)
    forms, fixed_counts = Counter(), Counter()
    scores = [0, 0]
    examples = []
    label = [sum(1<<k for k,g in enumerate(strong_basis) if (g>>j)&1)
             for j in range(lift.names)]
    old_bits = np.array([(old>>j)&1 for j in range(lift.names)], dtype=np.int8)
    new_bits = np.array([(after>>j)&1 for j in range(lift.names)], dtype=np.int8)
    labels = np.array(label, dtype=(np.uint64 if len(strong_basis)<=64 else object))
    for j in sorted(seen):
        block, address = bisect_right(lift.ends, j), j%225
        fixed_counts[block,address] += 1
        frame = lift.frames[block]
        sites = [lift.slot(j, s) for s in range(60)]
        bits = [int(new_bits[i])^(v<0) for i,v in zip(sites, frame)]
        for b in (0, 1):
            failures = [bits[s]==bits[s+1]==b for s in range(0,60,2)]
            scores[b] += min(sum(failures[:15]), sum(failures[15:]))
        if len(examples)<3:
            examples.append((j, sites, [int(v<0) for v in frame], bits))
        if (block,address) in wrong:
            m,b = lift.equation(j, address)
            if (old&m).bit_count()%2==b:
                value = 0
                for s in marked_slots(address):
                    value ^= label[sites[s]]
                forms[value] += 1
    stock = {(typ,neg): np.array([deck.per_clone-deck.drawn[i]
                                  for i in range(lift.clones)], dtype=np.int64)
             for (typ,neg), deck in lift.decks.items()}
    histograms, free = {}, Counter()
    for b,a,positions in lift.strata():
        count = len(positions)-fixed_counts[b,a]
        if not count:
            continue
        if (b,a) not in wrong:
            free[b] += count
            continue
        frame = lift.frames[b]
        selected = np.empty((count,4),dtype=np.int16)
        bits = np.empty_like(selected)
        slots = marked_slots(a)
        for k,s in enumerate(slots):
            lit = frame[s]
            pool = stock[abs(lit),lit<0]
            draw = rng.multivariate_hypergeometric(pool, count, method="marginals")
            pool -= draw
            selected[:,k] = lift.offsets[abs(lit)]+rng.permutation(
                np.repeat(np.arange(lift.clones, dtype=np.int16), draw))
            bits[:,k] = new_bits[selected[:,k]]^(lit<0)
        eligible = old_bits[selected].sum(axis=1)%2 == (1^(sum(frame[s]<0 for s in slots)%2))
        active = np.bitwise_xor.reduce(labels[selected[eligible]], axis=1)
        unique, counts = np.unique(active, return_counts=True)
        forms.update({int(v): int(n) for v,n in zip(unique,counts)})
        pairs = bits.reshape(count,2,2).sum(axis=2)
        cell = (pairs[:,0]==0)*8 + (pairs[:,0]==2)*4 + (pairs[:,1]==0)*2 + (pairs[:,1]==2)
        histograms[b,a] = np.bincount(cell,minlength=16).reshape(2,2,2,2)
    bits_left = {}
    for (typ,neg), quotas in stock.items():
        start = lift.offsets[typ]
        ones = int(quotas@new_bits[start:start+lift.clones])
        bits_left[typ,neg] = [int(quotas.sum())-ones, ones]
    for b,frame in enumerate(lift.frames):
        def draw_ones(s, cells):
            lit = frame[s]
            left = bits_left[abs(lit),lit<0]
            number = int(cells.sum())
            picked = int(rng.hypergeometric(left[1],left[0],number))
            left[0] -= number-picked
            left[1] -= picked
            ones = number-picked if lit<0 else picked
            return rng.multivariate_hypergeometric(cells.ravel(),ones,method="marginals").reshape(cells.shape)
        allocations = [(free[b], None, range(30))] if free[b] else []
        for (block,a),hist in histograms.items():
            if block==b:
                remaining = [j for j in range(30) if j not in (a//15,15+a%15)]
                allocations.append((int(hist.sum()),hist,remaining))
        for count, initial, pairs in allocations:
            increment = bulk_native_orientations(count,draw_ones,initial=initial,pairs=pairs)
            scores = [x+y for x,y in zip(scores,increment)]
    assert all(left==[0,0] for left in bits_left.values())
    private = scored_private(examples)+scored_private(
        [(j,ns,ss,[1-v for v in bits]) for j,ns,ss,bits in examples])
    return forms, tuple(scores), private


def original_update(seed, rare, preserve_errors=True):
    lift = FrameInventory(seed, rare)
    (rows,pairs,_),(lift,names,gauge,seen) = paired_observations(seed,lift=lift,frame_at=lift.frame_at)
    coordinates = recover(rows,pairs).coordinates
    records,indices = signal_rows(lift,names,gauge,seen)
    reference,loss = acquire_reference(coordinates,records,names,lift.pivots**3)
    covered,wrong = cover_missed(lift,coordinates,reference,records,indices,names,seen)
    x = balanced_start(coordinates,reference,covered,preserve_errors=preserve_errors)
    def raw(word):
        return sum((word[names[j]]^gauge[j])<<j for j in range(lift.names))
    old, h = raw(x), raw(reference)
    kept, good, active_errors = [], [], []
    for j in open_positions(lift.pivots,PENALTY,lift.rng):
        seen.add(j)
        mask,b = lift.equation(j,j%225)
        if (old&mask).bit_count()%2==b:
            kept.append(mask)
            if (h&mask).bit_count()%2==b:
                good.append(mask)
            else:
                active_errors.append(mask)
    fair = lift.rng.getrandbits(lift.names)
    delta = linear_solve((m,((old^fair)&m).bit_count()%2) for m in kept)
    after = fair^delta
    assert all(((after^old)&m).bit_count()%2==0 for m in kept)
    weak = moments(lift,old)[0] <= F(1,20000)
    small = phase_classes(lift,old^h,good)[0] if weak else []
    forms,scores,private = complete_scores(lift,seen,old,after,small,wrong,seed+7744)
    chance = None
    if weak:
        lower,upper,rank,_ = residual_probability(forms,state_cap=5000)
        chance = float(lower/2),float(upper/2),rank
    if preserve_errors:
        assert not forms and not active_errors
    return (loss,len(covered),moments(lift,old)[0],sum(forms.values()),forms[0] if weak else None,
            len(active_errors),chance,moments(lift,after)[0],scores,private)


if __name__=="__main__":
    print("literal and articulation-chain optima",local_objectives(),flush=True)
    print("signed starts and exact reference-error cosets",initializer_controls(),flush=True)
    print("literal independent group decisions and unpinned connector control",connector_fibers(),flush=True)
    print("numbered clauses only, original and decorated native entries",native_entry(),flush=True)
    for seed, rare, keep in ((8719,True,True),(3491,True,True),(2680,True,True),
                             (8719,False,False),(3491,False,False),(2680,False,True)):
        print("blind signed comparison, actual sweep and both native orientations",seed,rare,keep,
              original_update(seed,rare,keep),flush=True)
