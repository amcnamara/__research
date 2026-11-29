"""Exact conditional polarization and uniform draws modulo homogeneous type shifts."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import comb, lcm
from random import Random

import numpy as np

from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_recent_clone_histories_on_one_folded_sat_trajectory import turn_rows
from first_polarized_fill_on_received_folded_socket_marks import moments, score_at_stop
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import SignedSockets


def bits(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length()-1
        mask ^= one


def echelon(rows):
    pivots = {}
    for row in rows:
        while row:
            col = row.bit_length()-1
            if col not in pivots:
                pivots[col] = row
                break
            row ^= pivots[col]
    for col in sorted(pivots):
        row = pivots[col]
        for j in reversed(list(bits(row^(1<<col)))):
            if j in pivots:
                row ^= pivots[j]
        pivots[col] = row
    return pivots


def kernel_basis(rows,n):
    pivots = echelon(rows)
    out = {j:1<<j for j in range(n) if j not in pivots}
    for i,row in pivots.items():
        for j in bits(row^(1<<i)):
            out[j] |= 1<<i
    return list(out.values())


def span(generators):
    word = 0
    yield word
    for j in range(1,1<<len(generators)):
        word ^= generators[(j&-j).bit_length()-1]
        yield word


def core_rows(kept,n):
    sites = [list(bits(m)) for m in kept]
    incidences = [set() for _ in range(n)]
    for j,edge in enumerate(sites):
        for i in edge:
            incidences[i].add(j)
    queue = deque(i for i,rows in enumerate(incidences) if len(rows)==1)
    while queue:
        i = queue.popleft()
        if not incidences[i]:
            continue
        j = next(iter(incidences[i]))
        for vertex in sites[j]:
            incidences[vertex].remove(j)
            if len(incidences[vertex])==1:
                queue.append(vertex)
    return {i for i,rows in enumerate(incidences) if rows}, set().union(*incidences)


def relative_basis(kernel, blocks):
    """Split physical directions into observable changes and invisible type shifts."""
    pivots = {}
    invisible = []
    for physical in kernel:
        observed = physical
        keep = 0
        for block in blocks:
            keep |= block
            if physical & (block&-block):
                observed ^= block
        observed &= keep
        while observed:
            i = observed.bit_length()-1
            if i not in pivots:
                pivots[i] = observed,physical
                break
            reduced,preimage = pivots[i]
            observed ^= reduced
            physical ^= preimage
        if not observed:
            invisible.append(physical)
    return [pair[1] for pair in pivots.values()],invisible


def polarized(word,blocks):
    sizes = [m.bit_count() for m in blocks]
    counts = [n-2*(m&word).bit_count() for m,n in zip(blocks,sizes)]
    if len(set(sizes))==1:
        n = sizes[0]
        squares = sum(c*c for c in counts)
        return 2500*squares > len(blocks)*n*n and 4*sum(c**4 for c in counts)>n*n*squares
    total = sum(sizes)
    second = sum(F(c*c,n) for c,n in zip(counts,sizes))/total
    fourth = sum(F(c**4,n**3) for c,n in zip(counts,sizes))/total
    return second>F(1,2500) and 4*fourth>second


def choose_from_fiber(old, classes, invisible, rng):
    if not classes:
        return None
    delta = rng.choice(classes)
    for vector in invisible:
        if rng.getrandbits(1):
            delta ^= vector
    return old^delta


def isolated_polarization(old,kept,blocks):
    n = sum(b.bit_count() for b in blocks)
    live = 0
    for mask in kept:
        live |= mask
    live_blocks = [b&live for b in blocks if b&live]
    live_kernel = [g for g in kernel_basis(kept,n) if g&live]
    changes,_ = relative_basis(live_kernel,live_blocks)
    scale = lcm(*(b.bit_count() for b in blocks))**3
    good = 0
    for d in span(changes):
        ways = Counter({(0,0):1})
        for block in blocks:
            size = block.bit_count()
            occupied = block&live
            fixed = occupied.bit_count()-2*((old^d)&occupied).bit_count()
            free = size-occupied.bit_count()
            contributions = Counter()
            for j in range(free+1):
                spin = fixed+free-2*j
                contributions[scale*spin**2//size,scale*spin**4//size**3] += comb(free,j)
            update = Counter()
            for (s,r),left in ways.items():
                for (u,v),right in contributions.items():
                    update[s+u,r+v] += left*right
            ways = update
        good += sum(count for (s,r),count in ways.items() if 2500*s>scale*n and 4*r>s)
    free_sites = n-live.bit_count()
    return len(changes),free_sites,F(good,1<<(len(changes)+free_sites))


def literal_quotients():
    masks = (7,11,28,48,98,113)
    blocks = (3,28,96)
    tests = 0
    for subset in range(1<<len(masks)):
        kept = [m for j,m in enumerate(masks) if subset>>j&1]
        kernel = kernel_basis(kept,7)
        changes,gauges = relative_basis(kernel,blocks)
        assert len(changes)+len(gauges)==len(kernel)
        for x in (0,13,61,113):
            brute = {w for w in range(128) if all(not (m&(x^w)).bit_count()%2 for m in kept)}
            actual = set()
            good = 0
            for delta in span(changes):
                phase = polarized(x^delta,blocks)
                good += phase
                for g in span(gauges):
                    y = x^delta^g
                    assert phase == polarized(y,blocks)
                    actual.add(y)
            assert actual == brute
            assert good*(1<<len(gauges)) == sum(polarized(w,blocks) for w in brute)
            assert isolated_polarization(x,kept,blocks)[2] == F(good,1<<len(changes))
            tests += len(brute)
    return tests


def growing_isolated_control():
    n = 4096
    dimension,free,chance = isolated_polarization(0,[],[(1<<n)-1])
    assert (dimension,free)==(0,n)
    assert chance == F(2*sum(comb(n,j) for j in range(n//4)),1<<n)
    return n,chance.numerator.bit_length(),chance.denominator.bit_length()


def contradiction(rows):
    """Return labels of an odd-target zero direction, preferring two conflicting copies."""
    seen = {}
    for label,m,b in rows:
        if (m,1^b) in seen:
            return [label,seen[m,1^b]]
        seen[m,b] = label
    pivots = {}
    for j,(label,m,b) in enumerate(rows):
        support = 1<<j
        while m:
            i = m.bit_length()-1
            if i not in pivots:
                pivots[i] = m,b,support
                break
            v,k,trace = pivots[i]
            m,b,support = m^v,b^k,support^trace
        if not m and b:
            return [rows[i][0] for i in bits(support)]
    return []


def joint_native_scores(lift,passing,other,seen,seed):
    """Score one word and both orientations of a second on one full socket matching."""
    rng = np.random.default_rng(seed)
    totals = [0,0,0]
    seen_blocks = Counter()
    words = passing,other,other^((1<<lift.names)-1)
    for j in sorted(seen):
        block = j//lift.copies
        seen_blocks[block] += 1
        frame = lift.frames[block]
        names = [lift.slot(j,v) for v in range(60)]
        for h,word in enumerate(words):
            truth = [((word>>i)&1)^(s<0) for i,s in zip(names,frame)]
            cases = [not (truth[i] or truth[i+1]) for i in range(0,60,2)]
            totals[h] += min(sum(cases[:15]),sum(cases[15:]))
    stock = {}
    for key,deck in lift.decks.items():
        typ,sign = key
        local = (1<<lift.clones)-1
        x,y = ((w>>lift.offsets[typ]) & local for w in (passing,other))
        four = [(x if a&1 else local^x)&(y if a&2 else local^y) for a in range(4)]
        stock[key] = np.array([deck.remaining_ones(m) for m in four],dtype=np.int64)
        assert stock[key].sum()==deck.left
    def deal(literal,buckets):
        key = abs(literal),literal<0
        chosen = rng.multivariate_hypergeometric(stock[key],int(buckets.sum()),method="marginals")
        stock[key] -= chosen
        available = buckets.copy()
        by_value = np.zeros((4,*buckets.shape),dtype=np.int64)
        for value,number in enumerate(chosen):
            take = available if value==3 else rng.multivariate_hypergeometric(
                available.ravel(),int(number),method="marginals").reshape(buckets.shape)
            by_value[value^(3 if literal<0 else 0)] = take
            if value!=3:
                available -= take
        return by_value
    for block,frame in enumerate(lift.frames):
        keys = np.array([0],dtype=np.int64)
        sizes = np.array([lift.copies-seen_blocks[block]],dtype=np.int64)
        for row in range(30):
            left = deal(frame[2*row],sizes)
            both = deal(frame[2*row+1],left)
            parts = {}
            for b,a in product(range(4),repeat=2):
                increments = (int((a|b)&1==0),int((a|b)&2==0),int((a&b)&2!=0))
                shift = sum(hit<<(4*(i+3*int(row>=15))) for i,hit in enumerate(increments))
                if shift not in parts:
                    parts[shift] = both[b,a].copy()
                else:
                    parts[shift] += both[b,a]
            codes,counts = [],[]
            for shift,weights in parts.items():
                live = weights!=0
                codes.append(keys[live]+shift)
                counts.append(weights[live])
            codes = np.concatenate(codes)
            counts = np.concatenate(counts)
            order = np.argsort(codes,kind="stable")
            codes = codes[order]
            first = np.r_[0,np.flatnonzero(codes[1:]!=codes[:-1])+1]
            keys,sizes = codes[first],np.add.reduceat(counts[order],first)
        assert int(sizes.sum())==lift.copies-seen_blocks[block]
        for i in range(3):
            plus = (keys>>(4*i))&15
            minus = (keys>>(4*(i+3)))&15
            totals[i] += int(np.dot(sizes,np.minimum(plus,minus)))
    assert all(not counts.any() for counts in stock.values())
    return tuple(totals)


def literal_joint_scores():
    rng = Random(917411)
    tested = 0
    for trial in range(16):
        lift = FoldedLift(trial)
        lift.clones = 1
        lift.copies = 3
        lift.pivots = 4*lift.copies
        lift.names = len(lift.types)
        lift.offsets = {v:i for i,v in enumerate(lift.types)}
        lift.decks = {key:SignedSockets(1,lift.pivots) for key in lift.decks}
        a,b = (rng.getrandbits(lift.names) for _ in range(2))
        actual = joint_native_scores(lift,a,b,set(),trial)
        expect = [0,0,0]
        for frame in lift.frames:
            for j,word in enumerate((a,b,b^((1<<lift.names)-1))):
                truths = [((word>>lift.offsets[abs(v)])&1)^(v<0) for v in frame]
                misses = [not any(truths[i:i+2]) for i in range(0,60,2)]
                expect[j] += min(sum(misses[:15]),sum(misses[15:]))*lift.copies
                tested += 30*lift.copies
        assert actual == tuple(expect)
    return tested


def exact_first_fiber(seed,time,do_score=True):
    lift = FoldedLift(seed)
    blocks = [((1<<lift.clones)-1)<<i for i in sorted(lift.offsets.values())]
    x = lift.rng.getrandbits(lift.names)
    prior = x
    seen = set()
    for t in range(1,time+1):
        assert not polarized(x,blocks)
        y,kept = turn_rows(lift,x,seen,prior)
        if t != time:
            prior,x = x,y
    assert polarized(y,blocks)
    s,r = moments(lift,y)
    assert s>F(1,2500) and 4*r>s
    core,active = core_rows(kept,lift.names)
    core_mask = sum(1<<i for i in core)
    restricted = [b&core_mask for b in blocks if b&core_mask]
    kernel = kernel_basis(kept,lift.names)
    core_changes,_ = relative_basis(kernel,restricted)
    changes,gauges = relative_basis(kernel,blocks)
    good = []
    by_core = Counter()
    for d in span(changes):
        code = d&core_mask
        for block in restricted:
            if d & (block&-block):
                code ^= block
        if polarized(x^d,blocks):
            good.append(d)
            by_core[code] += 1
        else:
            by_core[code] += 0
    assert len(by_core)==1<<len(core_changes)
    constrained_rank,isolated,independent_price = isolated_polarization(x,kept,blocks)
    assert independent_price == F(len(good),1<<len(changes))
    native = None
    if do_score:
        drawn = choose_from_fiber(x,good,gauges,Random(135011+seed))
        assert polarized(drawn,blocks) and all(not ((drawn^x)&e).bit_count()%2 for e in kept)
        if seed == 2705:
            native = joint_native_scores(lift,drawn,y,seen,77321)
            assert min(native[1:])*16>=45*lift.pivots>native[0]*16
        else:
            native = score_at_stop(lift,drawn,seen,923401+seed)
    typed = [(i,sum(1<<v for v,b in enumerate(blocks) if (b&kept[i]).bit_count()%2),
              (x&kept[i]).bit_count()%2) for i in sorted(active)]
    odd = contradiction(typed)
    total_mask = 0
    for i in odd:
        total_mask ^= kept[i]
    assert odd and (x&total_mask).bit_count()%2 == 1
    assert all((total_mask&b).bit_count()%2==0 for b in blocks)
    return (len(core),len(active),len(core_changes),len(odd),len(changes),constrained_rank,
            isolated,len(gauges),
            sorted(by_core.values()),len(good),1<<len(changes),native)


if __name__ == "__main__":
    print("literal unequal-cloud affine outputs",literal_quotients(),flush=True)
    print("isolated cloud size and exact probability bit lengths",growing_isolated_control())
    print("literal same-layout three-word native row evaluations",literal_joint_scores(),flush=True)
    for seed,t in ((2620,1),(2680,3),(2685,13),(2703,16),(2705,3)):
        print("first-entrance fiber",seed,t,exact_first_fiber(seed,t),flush=True)
