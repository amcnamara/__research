"""Read the remaining honest-error forms on a whole conditional original-degree layout."""

from collections import Counter, defaultdict
from fractions import Fraction as F

import numpy as np

from affine_heat_bath_on_received_signed_marks import PENALTY, power_bounds
from check_consecutive_fills_on_the_shared_scope_folded_sat_family import ordinary_block
from check_full_conditional_polarization_at_a_retained_folded_sat_core import echelon, kernel_basis
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_strong_signed_group_donors_in_a_retained_folded_sat_fiber import coset_bounds, group_moment
from css_regular_recognition import linear_solve
from first_polarized_fill_on_received_folded_socket_marks import affine_step
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import bulk_score, marked_slots


def source(seed, history, balanced):
    lift = FoldedLift(seed)
    if balanced:
        word = 0
        for offset in lift.offsets.values():
            for j in lift.rng.sample(range(lift.clones),lift.clones//2):
                word |= 1<<(offset+j)
    else:
        word = lift.rng.getrandbits(lift.names)
    previous = word
    seen = set()
    for step in range(history):
        new,_ = affine_step(lift,word,previous,seen)
        previous,word = word,new
    good = []
    for j in open_positions(lift.pivots,PENALTY,lift.rng):
        frame = lift.frames[j//lift.copies]
        if not sum(frame[i]<0 for i in marked_slots(j))%2:
            continue
        m,b = lift.equation(j,j%225)
        assert b==0
        seen.add(j)
        if (word&m).bit_count()%2==0:
            good.append(m)
    small,bounds = phase_classes(lift,word,good)
    return lift,word,seen,small,len(good),bounds


def phase_classes(lift,word,good):
    blocks = [((1<<lift.clones)-1)<<start for start in lift.offsets.values()]
    kernel = kernel_basis(good,lift.names)
    high = [group_moment(word^g,blocks)>F(83,100) for g in kernel]
    assert any(high)
    pivot = high.index(True)
    small = [(g^kernel[pivot] if high[i] else g) for i,g in enumerate(kernel) if i!=pivot]
    low_upper = coset_bounds(word,small,blocks)[1]
    high_lower = coset_bounds(0,small,blocks)[0]
    # The zero honest word is in the space and is high. Certify both entire classes directly.
    assert low_upper<F(83,100)<high_lower and len(small)==len(kernel)-1
    assert all((g&m).bit_count()%2==0 for g in small for m in good)
    return small,(low_upper,high_lower)


def pool_deal(stock, amounts, rng):
    """Allocate one signed socket to each member of each existing parity bucket."""
    keys = list(amounts)
    avail = np.array([amounts[k] for k in keys],dtype=np.int64)
    labels,counts = stock
    sample = rng.multivariate_hypergeometric(counts,int(avail.sum()),method="marginals")
    counts -= sample
    result = Counter()
    for label,number in zip(labels,sample):
        if not number:
            continue
        placed = rng.multivariate_hypergeometric(avail,int(number),method="marginals")
        avail -= placed
        for key,count in zip(keys,placed):
            if count:
                result[key^label] += int(count)
    assert not avail.any()
    return result


def complete_errors(lift,old,seen,small,seed):
    rng = np.random.default_rng(seed)
    labels = [sum(1<<(j+1) for j,g in enumerate(small) if g>>i&1) | (old>>i&1)
              for i in range(lift.names)]
    stock = {}
    for (typ,sign),deck in lift.decks.items():
        counts = Counter()
        for i in range(lift.clones):
            counts[labels[lift.offsets[typ]+i]] += deck.per_clone-deck.drawn[i]
        assert sum(counts.values())==deck.left
        stock[typ,sign] = list(counts),np.array(list(counts.values()),dtype=np.int64)
    exposed = Counter()
    result = Counter()
    for j in seen:
        block,addr = j//lift.copies,j%225
        slots = marked_slots(addr)
        if sum(lift.frames[block][s]<0 for s in slots)%2:
            continue
        label = 0
        for s in slots:
            label ^= labels[lift.queried[j,s]]
        result[label] += 1
        exposed[block,addr] += 1
    for block,frame in enumerate(lift.frames):
        for addr in range(225):
            lits = [frame[s] for s in marked_slots(addr)]
            if sum(lit<0 for lit in lits)%2:
                continue
            count = lift.copies//225 + ((addr-block*lift.copies)%225<lift.copies%225)
            hist = Counter({0:count-exposed[block,addr]})
            for lit in lits:
                hist = pool_deal(stock[abs(lit),lit<0],hist,rng)
            result.update(hist)
    assert sum(result.values())==1904704
    return {label>>1:number for label,number in result.items() if label&1},sum(exposed.values())


def attainable_price(forms):
    """Satisfy high-multiplicity nonzero equations first and count all missed copies."""
    pivots = {}
    for mask,number in sorted(forms.items(),key=lambda item:-item[1]):
        row,rhs = mask,1
        while row:
            col = row.bit_length()-1
            if col not in pivots:
                pivots[col] = row,rhs
                break
            basis,b = pivots[col]
            row,rhs = row^basis,rhs^b
    word = 0
    for col,(row,b) in sorted(pivots.items()):
        if ((word & row).bit_count()%2)!=b:
            word ^= 1<<col
    missed = sum(number for mask,number in forms.items() if (word&mask).bit_count()%2!=1)
    return missed,word


def residual_probability(forms,t=PENALTY,precision=160,state_cap=None):
    """Outward dyadics for the event that the sampled residual system has a solution."""
    pivots = {}
    coordinates = {}
    for mask in forms:
        row,comb = mask,0
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                bit = 1<<len(pivots)
                pivots[i] = row,bit
                comb ^= bit
                break
            other,bit = pivots[i]
            row,comb = row^other,comb^bit
        coordinates[mask] = comb
    rank = len(pivots)
    assignments = range(1<<rank)
    scale = 1<<precision
    probabilities = {(1<<len(assignments))-1:(scale,scale)}
    peak = 1
    omitted = 0
    for mask,mult in sorted(forms.items(),key=lambda pair:-pair[1]):
        qmin,qmax = power_bounds(t,mult,precision)
        feasible = sum(1<<x for x in assignments if (x & coordinates[mask]).bit_count()%2)
        new = {}
        for old,(lo,hi) in probabilities.items():
            for part,lower,upper in ((old,qmin,qmax),(old&feasible,scale-qmax,scale-qmin)):
                if not part:
                    continue
                a,b = new.get(part,(0,0))
                new[part] = a+lo*lower//scale,b+(hi*upper+scale-1)//scale
        if state_cap and len(new)>state_cap:
            keep = sorted(new,key=lambda part:new[part][1],reverse=True)[:state_cap]
            survivors = {part:new[part] for part in keep}
            omitted += sum(hi for lo,hi in new.values())-sum(hi for lo,hi in survivors.values())
            new = survivors
        probabilities = new
        peak = max(peak,len(new))
    lower = F(sum(lo for lo,hi in probabilities.values()),scale)
    upper = F(omitted+sum(hi for lo,hi in probabilities.values()),scale)
    return lower,upper,rank,peak


def literal_residual():
    checked = 0
    for signs in range(16):
        # Four affine rows in two correction variables; add a compulsory-zero class in half the cases.
        masks = [1,2,3,1 if signs&1 else 0]
        forms = Counter({mask:1+int(bool(signs>>(i%4)&1)) for i,mask in enumerate(masks)})
        rows = [mask for mask,number in forms.items() for _ in range(number)]
        for t in (F(1,3),F(4,5),PENALTY):
            correct = F(0)
            for selected in range(1<<len(rows)):
                yes = any(all(not (selected>>i&1) or (row & x).bit_count()%2
                              for i,row in enumerate(rows)) for x in range(4))
                if yes:
                    size = selected.bit_count()
                    correct += (1-t)**size*t**(len(rows)-size)
            lo,hi,_,_ = residual_probability(forms,t)
            assert lo<=correct<=hi and hi-lo<F(1,10**35)
            checked += 1
    return checked


def literal_two_stage():
    comparisons = 0
    for old in range(1,32,2):
        good = [m for m in (3,5,9,17,15) if (m & old).bit_count()%2==0]
        errors = [m for m in (3,5,7,11,19,21) if (m & old).bit_count()%2]
        for f in range(1<<len(good)):
            keep = [m for i,m in enumerate(good) if f>>i & 1]
            small = kernel_basis(keep+[1],5)
            forms = [sum(1<<i for i,g in enumerate(small) if (m&g).bit_count()%2)
                     for m in errors]
            for e in range(1<<len(errors)):
                selected = [m for i,m in enumerate(errors) if e>>i & 1]
                words = [x for x in range(32) if all((x&m).bit_count()%2==0 for m in keep)
                         and all((x&m).bit_count()%2==1 for m in selected)]
                can_correct = any(all(not (e>>j & 1) or (v&z).bit_count()%2
                                      for j,v in enumerate(forms)) for z in range(1<<len(small)))
                assert words and 2*sum(not (x&1) for x in words)==int(can_correct)*len(words)
                comparisons += 1
    return comparisons


def priced_source(seed, history, balanced):
    lift,x,seen,small,good,bounds = source(seed,history,balanced)
    forms,exposed = complete_errors(lift,x,seen,small,seed+71283)
    missed,word = attainable_price(forms)
    unavoidable = forms.get(0,0)
    assert unavoidable<=missed<=sum(forms.values())
    lo,hi,rank,peak = residual_probability(forms)
    assert hi-lo<F(1,10**30)
    return (seed,history,good,len(small),bounds,exposed,sum(forms.values()),len(forms),
            unavoidable,missed,rank,peak,float(lo/2),float(hi/2))



def watched_trajectory(seed, stops):
    lift = FoldedLift(seed)
    old = lift.rng.getrandbits(lift.names)
    seen = set()
    snapshots = []
    for step in range(1,max(stops)+1):
        good,kept = [],[]
        for j in open_positions(lift.pivots,PENALTY,lift.rng):
            seen.add(j)
            mask,b = lift.equation(j,j%225)
            if (old & mask).bit_count()%2==b:
                kept.append(mask)
                if b==0:
                    good.append(mask)
        if step in stops:
            small,bounds = phase_classes(lift,old,good)
            assert len(small)<63
            labels = [sum(1<<(j+1) for j,g in enumerate(small) if g>>i & 1) | (old>>i & 1)
                      for i in range(lift.names)]
            snapshots.append((step,bounds,np.array(labels,dtype=np.uint64)))
        fair = lift.rng.getrandbits(lift.names)
        old = fair^linear_solve((m,((old^fair)&m).bit_count()%2) for m in kept)
    return lift,old,seen,snapshots


def shared_physical_completion(seed,stops):
    lift,word,seen,snapshots = watched_trajectory(seed,stops)
    rng = np.random.default_rng(seed+98931)
    stock = {(typ,negative):np.array([deck.per_clone-deck.drawn[j] for j in range(lift.clones)],
                                     dtype=np.int64) for (typ,negative),deck in lift.decks.items()}
    bits = np.array([(word>>i)&1 for i in range(lift.names)],dtype=np.int8)
    by_address = defaultdict(list)
    for j in sorted(seen):
        by_address[j//lift.copies,j%225].append(
            [lift.queried[j,s] for s in marked_slots(j)])
    forms = [Counter() for item in snapshots]
    partial = [Counter() for frame in lift.frames]
    unseen = [np.zeros(225,dtype=np.int64) for frame in lift.frames]
    wrong = counted = 0
    for b,frame in enumerate(lift.frames):
        for a in range(225):
            size = lift.copies//225+int((a-b*lift.copies)%225<lift.copies%225)
            lits = [frame[s] for s in marked_slots(a)]
            known = by_address[b,a]
            price_errors = sum(v<0 for v in lits)%2==0
            fixed = len(known)
            take = size if price_errors else fixed
            unseen[b][a] = size-take
            if not take:
                continue
            names = np.empty((take,4),dtype=np.int16)
            if fixed:
                names[:fixed] = known
            if take>fixed:
                for col,lit in enumerate(lits):
                    pool = stock[abs(lit),lit<0]
                    counts = rng.multivariate_hypergeometric(pool,take-fixed,method="marginals")
                    pool -= counts
                    names[fixed:,col] = lift.offsets[abs(lit)]+rng.permutation(
                        np.repeat(np.arange(lift.clones,dtype=np.int16),counts))
            if price_errors:
                counted += take
                for votes,(_,_,labels) in zip(forms,snapshots):
                    parities = np.bitwise_xor.reduce(labels[names],axis=1)
                    values,numbers = np.unique(parities[parities%2==1]>>1,return_counts=True)
                    votes.update({int(v):int(n) for v,n in zip(values,numbers)})
            truth = bits[names] ^ np.array([v<0 for v in lits],dtype=np.int8)
            wrong += int((truth.sum(axis=1)%2==0).sum())
            plus = ~truth[:,:2].any(axis=1)
            minus = ~truth[:,2:].any(axis=1)
            for key,n in enumerate(np.bincount(plus.astype(np.int8)+2*minus,minlength=4)):
                if n:
                    partial[b][a,key&1,key>>1] += int(n)
    assert counted==1904704
    scalar_stock = {}
    for (typ,neg),counts in stock.items():
        start = lift.offsets[typ]
        scalar_stock[typ,neg] = [int(counts@bits[start:start+lift.clones]),int(counts.sum())]
    native = 0
    for b,frame in enumerate(lift.frames):
        def draw(slot,buckets):
            lit = frame[slot]
            key = abs(lit),lit<0
            ones,total = scalar_stock[key]
            n = int(buckets.sum())
            take = int(rng.hypergeometric(ones,total-ones,n))
            scalar_stock[key] = [ones-take,total-n]
            truths = n-take if lit<0 else take
            return rng.multivariate_hypergeometric(buckets.ravel(),truths,method="marginals").reshape(buckets.shape)
        cells = list(partial[b])
        hist = np.array([partial[b][c] for c in cells],dtype=np.int64)[:,None,None]
        if cells:
            native += ordinary_block(cells,hist,lambda slot,counts:counts-draw(slot,counts))
        bad,loss = bulk_score(unseen[b],draw)
        wrong += bad
        native += loss
    assert all(values==[0,0] for values in scalar_stock.values())
    data = []
    for (step,bounds,labels),votes in zip(snapshots,forms):
        missed,_ = attainable_price(votes)
        rank = len(echelon(votes))
        # The attainable / singleton interval remains valid for larger residual ranks.
        lo,hi,_,peak = residual_probability(votes,state_cap=10000 if rank>8 else None)
        if rank<=8:
            assert hi-lo<F(1,10**29)
        data.append((step,rank,sum(votes.values()),votes.get(0,0),missed,peak,
                     float(lo/2),float(hi/2)))
    return len(seen),wrong,native,data


if __name__=="__main__":
    print("literal erasure prices and full two-stage comparisons",literal_residual(),literal_two_stage(),flush=True)
    for spec in ((8719,0,True),(3491,5,False),(2680,13,False)):
        print("conditional error coins and true high probability bounds",priced_source(*spec),flush=True)
    shared = shared_physical_completion(3491,(2,5,8))
    assert shared[:3]==(18644,28572701,160082938)
    assert all(619000<row[3]<831000 for row in shared[3])
    assert 2.15e-12<shared[3][1][-2]<=shared[3][1][-1]<2.20e-12
    print("one genuine trajectory, one socket completion and its terminal ordinary loss",shared,flush=True)
