"""Prove interval prices and replay successive true opportunities on one folded layout."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

import numpy as np

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_two_word_flux_at_folded_sat_polarization import log_bounds
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from first_polarized_fill_on_received_folded_socket_marks import affine_step, moments
from predicting_native_loss_at_a_folded_socket_stopping_time import stopped_means
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import marked_slots


def entropy_deficit(v, m):
    """Lower bound E I(r) from E r^2 >= v and E |r| <= m by two moment bounds."""
    return max(sum(v**k/F(2*k*(2*k-1)) for k in range(1, 17)),
               sum(v**(2*k-1)/F(m**(2*k-2)*2*k*(2*k-1)) for k in range(1, 17)))


def log_upper(x):
    t = 1-x
    return -sum(t**k/k for k in range(1, 13))


def interval_prices(mesh=4000):
    small = F(1, 20000)
    old_abs = F(71, 10000)
    assert old_abs**2 >= small
    assert 2*F(35, 10000)**2*59521 > 2*F(694, 1000)
    assert 2*F(25, 10000)**2*59521 > F(694, 1000)
    base_error = small**2 + F(1, 1000000)
    correct = (1-base_error)/2-F(25, 10000)
    assert (F(35, 10000)+(1-correct*2)/2+3*F(1, 1000000)/4)/correct < F(123, 10000)
    assert 120*F(1208, 1000)*correct*59521/DEGREE > F(1195, 1000)
    log2 = log_bounds(F(2))[1]
    prices = [F(-100), F(-100)]
    used = [0,0]
    for i in range(2*mesh):
        lo, hi = F(i, mesh), F(i+1, mesh)
        v = max(0*lo, lo-old_abs)
        if lo <= F(88, 100)+old_abs:
            chance = min(1, (1+hi**2)/2+F(123, 10000))
            bound = log2-entropy_deficit(v, F(88, 100))+F(1195, 1000)*log_upper(chance)
            prices[0] = max(prices[0], bound)
            used[0] += 1
        if F(1, 5) <= hi and lo <= 1+old_abs:
            upper = min(hi, F(55, 100))
            pair = max(F(1, 5)**2+(hi-F(1, 5))**2, upper**2+(hi-upper)**2)
            chance = min(1, (1+pair)/2+F(123, 10000))
            bound = log2-entropy_deficit(v, F(1))+F(1195, 1000)*log_upper(chance)
            prices[1] = max(prices[1], bound)
            used[1] += 1
    assert prices[0] < -F(8, 1000) and prices[1] < -F(8, 100)
    unavailable = 4*small
    modal_loss = F(24, 1000) + 8*(F(6, 100)+old_abs/4)/(1-F(32, 1000))+4*unavailable
    assert modal_loss+old_abs < F(55, 100)
    a = 1-PENALTY
    beta = -log_bounds(PENALTY)[0]
    q = a/(2-a)
    c0 = 59522*(beta*(F(1,2)+F(8,10**7))+log_bounds(1-a/2)[1])
    for s in (small, F(1,5)):
        assert c0 - s/2 + 59522*q*(s*s+F(1, 1000000)) < -F(8,10**6)
    wrong_cut = F(49997, 100000)
    tilted_wrong = (1-F(1, 1000000))/2-a/(4*(1-a))
    assert c0+59522*q*F(1, 1000000)-2*59522*(tilted_wrong-wrong_cut)**2 < -F(2,10**5)
    return used, tuple(map(float,prices)), float(modal_loss+old_abs)


def local_kernel(rows, names, before, a):
    eligible = [m for m,t in rows if (before&m).bit_count()%2 == t]
    choices = Counter()
    for flags in range(1<<len(eligible)):
        kept = [m for j,m in enumerate(eligible) if flags>>j & 1]
        words = [w for w in range(1<<names) if all(((w^before)&m).bit_count()%2==0 for m in kept)]
        p = a**len(kept)*(1-a)**(len(eligible)-len(kept))/len(words)
        for w in words:
            choices[w] += p
    return choices


def connector_marginals():
    internal = ((3, 0), (5, 1), (7, 1))
    outside = ((24, 1),)
    links = ((11, 0), (20, 1))
    checked = 0
    highest = F(0)
    for count, old, a in product(range(3), range(32), (F(1,3), F(5,7))):
        full = local_kernel(internal+outside+links[:count], 5, old, a)
        bare = local_kernel(internal, 3, old&7, a)
        for y in range(8):
            marginal = sum(full[y+8*k] for k in range(4))
            assert marginal <= 2**count*bare[y]
            highest = max(highest, marginal/bare[y])
            checked += 1
    return checked, highest


def ordinary_block(cells, hist, draw):
    number = int(hist.sum())
    for row in range(30):
        positive = row<15
        known = np.array([j>=0 and (j//15==row if positive else j%15==row-15)
                          for j,p,m in cells])
        vulnerable = np.array([p if positive else m for j,p,m in cells])[:,None,None]
        free = hist.copy()
        free[known] = 0
        left = draw(2*row,free)
        right = draw(2*row+1,np.stack((free-left,left)))
        hits = right[1] + np.where(known[:,None,None],hist*vulnerable,0)
        new = np.zeros((len(cells),hist.shape[1]+positive,hist.shape[2]+(not positive)),dtype=np.int64)
        new[:,:hist.shape[1],:hist.shape[2]] += hist-hits
        if positive:
            new[:,1:,:] += hits
        else:
            new[:,:,1:] += hits
        hist = new
    assert hist.sum() == number
    return int((hist.sum(axis=0)*np.minimum.outer(np.arange(16),np.arange(16))).sum())


def ordinary_score(lift, word, seen, seed):
    """Sample the complete ordinary score with all queried pairs fixed at their actual values."""
    rng = np.random.default_rng(seed)
    seen_counts = defaultdict(Counter)
    for j in seen:
        block = j//lift.copies
        frame = lift.frames[block]
        tags = marked_slots(j)
        truths = [((word>>lift.queried[j,s])&1) ^ (frame[s]<0) for s in tags]
        seen_counts[block][j%225, int(not any(truths[:2])), int(not any(truths[2:]))] += 1
    stock = {}
    for (typ,neg),deck in lift.decks.items():
        local = (word>>lift.offsets[typ])&((1<<lift.clones)-1)
        stock[typ,neg] = [deck.remaining_ones(local),deck.left]

    score = 0
    for block,frame in enumerate(lift.frames):
        measured = seen_counts[block]
        cells = [(-1,0,0),*measured]
        hist = np.array([lift.copies-sum(measured.values()),*measured.values()],dtype=np.int64)[:,None,None]
        def draw(slot,buckets):
            lit = frame[slot]
            key = abs(lit),lit<0
            ones,total = stock[key]
            n = int(buckets.sum())
            selected = int(rng.hypergeometric(ones,total-ones,n))
            stock[key] = [ones-selected,total-n]
            false = selected if lit<0 else n-selected
            pick = rng.multivariate_hypergeometric(buckets.ravel(),false,method="marginals")
            return pick.reshape(buckets.shape)
        score += ordinary_block(cells, hist, draw)
    assert all(pair==[0,0] for pair in stock.values())
    return score


def sixty_four_updates():
    lift = FoldedLift(2680)
    x = lift.rng.getrandbits(lift.names)
    previous = x
    seen = set()
    records = []
    entries = []
    inside = False
    for t in range(1,65):
        y, info = affine_step(lift,x,previous,seen)
        records.append(info)
        s,r = moments(lift,y)
        new = s>F(1,2500) and 4*r>s
        if new and not inside:
            entries.append(t)
        inside = new
        previous,x = x,y
    assert entries[0] == 3
    full = ordinary_score(lift,x,seen,48219)
    means = stopped_means(lift,x,seen)
    assert full == 162818261 and round(100*means[0]) == 16280512144
    return entries,len(seen),sum(v[2] for v in records),sum(v[3] for v in records),float(means[0]),full


def literal_blocks():
    rng = np.random.default_rng(31972)
    tested = 0
    for probability in (0.2, 0.5, 0.81):
        flags = (rng.random((1827,60)) < probability).astype(np.int64)
        hits = flags[:,::2]*flags[:,1::2]
        addr = rng.integers(0,225,len(flags))
        categories = []
        for i, j in enumerate(addr):
            if i % 5:
                categories.append((j,hits[i,j//15],hits[i,15+j%15]))
            else:
                categories.append((-1,0,0))
        cells = list(dict.fromkeys(categories))
        numbering = {v:i for i,v in enumerate(cells)}
        index = np.array([numbering[v] for v in categories])
        initial = np.bincount(index,minlength=len(cells))[:,None,None]
        def draw(slot, buckets):
            row = slot//2
            live = np.array([j<0 or (j//15!=row if row<15 else j%15!=row-15)
                             for j,p,m in categories])
            keys = [index[live],hits[live,:min(15,row)].sum(axis=1),
                    hits[live,15:row].sum(axis=1)]
            if slot % 2:
                keys.insert(0,flags[live,slot-1])
            full = np.zeros_like(buckets)
            out = np.zeros_like(full)
            np.add.at(full,tuple(keys),1)
            np.add.at(out,tuple(keys),flags[live,slot])
            assert np.array_equal(full,buckets)
            return out
        value = ordinary_block(cells,initial,draw)
        direct = int(np.minimum(hits[:,:15].sum(axis=1),hits[:,15:].sum(axis=1)).sum())
        assert value == direct
        tested += len(hits)
    return tested


if __name__ == "__main__":
    print("conditional entropy intervals, maximum prices and cloud loss",interval_prices(),flush=True)
    print("literal connector marginal prices",connector_marginals(),flush=True)
    print("literal scores with partly inspected pairs",literal_blocks(),flush=True)
    print("64 consecutive affine fills, entries, named opportunities, new correct, repeats, mean and score",
          sixty_four_updates(),flush=True)
