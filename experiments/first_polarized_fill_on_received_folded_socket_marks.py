"""First entry of the signed clone moments under successive affine fills on one matching."""

from collections import Counter
from fractions import Fraction as F

import numpy as np

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_noisy_typed_sweep_and_numbered_scores import scored_private
from css_regular_recognition import linear_solve
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import bulk_native_orientations


def moments(lift, word):
    n = lift.clones
    mask = (1 << n)-1
    counts = [n-2*((word >> start)&mask).bit_count() for start in lift.offsets.values()]
    return F(sum(u*u for u in counts),len(counts)*n**2), F(sum(u**4 for u in counts),len(counts)*n**4)


def affine_step(lift, word, previous, seen):
    rng = lift.rng
    kept = []
    opened = newly = reused = 0
    for j in open_positions(lift.pivots,PENALTY,rng):
        reused += j in seen
        seen.add(j)
        mask,target = lift.equation(j,j%225)
        opened += 1
        if (word&mask).bit_count()%2==target:
            kept.append(mask)
            newly += (previous&mask).bit_count()%2!=target
    fair = rng.getrandbits(lift.names)
    delta = linear_solve((mask,((word^fair)&mask).bit_count()%2) for mask in kept)
    after = fair^delta
    assert all(((after^word)&mask).bit_count()%2==0 for mask in kept)
    return after, (opened,len(kept),newly,reused,(after^word).bit_count())


def first_entry(seed, horizon):
    lift = FoldedLift(seed)
    rng = lift.rng
    word = rng.getrandbits(lift.names)
    previous = word
    record = []
    seen = set()
    for t in range(horizon+1):
        s,r = moments(lift,word)
        entered = s>F(1,2500) and 4*r>s
        if entered or t==horizon:
            return lift, word, previous, t, entered, (s,r), record, seen
        after, counts = affine_step(lift, word, previous, seen)
        record.append(counts)
        previous, word = word, after


def score_at_stop(lift, word, seen, seed):
    """Fill all remaining sockets at the stopping word, jointly scoring both orientations."""
    hist = np.random.default_rng(seed)
    counts = [0,0]
    examples = []
    per_block = Counter()
    for j in sorted(seen):
        block=j//lift.copies
        frame=lift.frames[block]
        names=[lift.slot(j,v) for v in range(60)]
        truths=[((word>>i)&1) ^ (s<0) for i,s in zip(names,frame)]
        per_block[block]+=1
        for b in range(2):
            fails=[truths[v]==truths[v+1]==b for v in range(0,60,2)]
            counts[b]+=min(sum(fails[:15]),sum(fails[15:]))
        if len(examples)<3:
            examples.append((j,names,[int(s<0) for s in frame],truths))
    stock={}
    for key,deck in lift.decks.items():
        typ,_ = key
        start=lift.offsets[typ]
        local=(word>>start)&((1<<lift.clones)-1)
        ones=deck.remaining_ones(local)
        stock[key]=[deck.left-ones,ones]
    for block,frame in enumerate(lift.frames):
        def draw(slot,buckets):
            lit=frame[slot]
            key=(abs(lit),lit<0)
            zeros,ones=stock[key]
            number=int(buckets.sum())
            selected=int(hist.hypergeometric(ones,zeros,number))
            stock[key]=[zeros-(number-selected),ones-selected]
            literal_ones=number-selected if lit<0 else selected
            sample=hist.multivariate_hypergeometric(buckets.ravel(),literal_ones,method='marginals')
            return sample.reshape(buckets.shape)
        increments=bulk_native_orientations(lift.copies-per_block[block],draw)
        counts=[a+b for a,b in zip(counts,increments)]
    assert all(z+o==0 for z,o in stock.values())
    private=scored_private(examples)
    private+=scored_private([(j,names,signs,[1-v for v in bits]) for j,names,signs,bits in examples])
    return tuple(counts),private
