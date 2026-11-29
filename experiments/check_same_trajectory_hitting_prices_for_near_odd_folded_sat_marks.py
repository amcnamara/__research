"""Exact rank-deletion drift and the original-rate polarized passage price."""

from fractions import Fraction as F
from itertools import product

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_consecutive_fills_on_the_shared_scope_folded_sat_family import ordinary_score
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_two_word_flux_at_folded_sat_polarization import log_bounds
from css_regular_recognition import linear_solve
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from first_polarized_fill_on_received_folded_socket_marks import moments
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import open_positions


def constants():
    a = 1-PENALTY
    d = F(DEGREE, 60)
    kmax = F(1000001,1000000)/2**49
    extra = (1-a)/(2*a*d) + kmax
    cut = F(233,500)
    assert (1-2*(cut+F(1,400)))/F(1000001,1000000) > F(1,16)
    good = F(505,1000)
    p = 1-(good/2+extra)/cut
    assert p > F(15,1000)
    cost = F(1)
    trace = []
    for _ in range(4):
        cost = cost/2 + extra
        trace.append(float(cost))
    worst = 1-cost/cut
    assert worst > F(35,1000)
    beta = -log_bounds(PENALTY)[0]
    rate = beta*d*kmax
    assert rate < F(431,10**17)
    bad_start = F(1,1000)**2/120
    bad_path = F(4,1000)*(-log_bounds(PENALTY)[1])*d
    assert min(bad_start, bad_path) > 10*rate
    return tuple(map(float,(extra,p,worst,rate,bad_start,bad_path))),trace


def basis(rows):
    pivots = {}
    for mask in rows:
        while mask:
            i = mask.bit_length()-1
            if i not in pivots:
                pivots[i] = mask
                break
            mask ^= pivots[i]
    return len(pivots)


def literal_drift():
    rows = ((7,0),(11,1),(13,0),(14,1),(7,1),(3,1),(9,0))
    n = 4
    words = range(1<<n)
    wrong = {w:tuple(((m&w).bit_count()%2) != b for m,b in rows) for w in words}
    checked = fills = 0
    for x,h,a in product(words,words,(F(1,4),F(3,5))):
        good = [j for j in range(len(rows)) if not wrong[h][j]]
        eligible = [j for j in good if not wrong[x][j]]
        bad_old_good_h = sum(wrong[x][j] for j in good)
        pclose = (1-a)**sum(ta and not old for ta,old in zip(wrong[h],wrong[x]))
        assert pclose >= (1-a)**sum(wrong[h])
        coloop = unspanned = mean_good = mean_all = F(0)
        for mask in range(1<<len(eligible)):
            kept = [j for i,j in enumerate(eligible) if mask>>i&1]
            prob = a**len(kept)*(1-a)**(len(eligible)-len(kept))
            chosen = [rows[j][0] for j in kept]
            rank = basis(chosen)
            coloop += prob*sum(basis(chosen[:i]+chosen[i+1:])<rank for i in range(len(chosen)))
            unspanned += prob*sum(basis(chosen+[rows[j][0]])>rank for j in eligible)
            actual = [w for w in words if all(not wrong[w][j] for j in kept)]
            assert {v^x^h for v in actual} == set(actual)
            errors = sum(sum(wrong[w]) for w in actual)
            good_errors = sum(sum(wrong[w][j] for j in good) for w in actual)
            mean_all += prob*errors/len(actual)
            mean_good += prob*good_errors/len(actual)
            fills += len(actual)
        assert a*unspanned == (1-a)*coloop
        assert mean_good == (bad_old_good_h+unspanned)/2
        assert mean_all <= F(sum(wrong[x]),2) + (1-a)*n/(2*a) + sum(wrong[h])
        checked += 1
    return checked,fills


def eligible_error_transform():
    masks = (7,11,13,14,7,3,9)
    tests = 0
    for rows in range(1<<len(masks)):
        selected = [m for j,m in enumerate(masks) if rows>>j&1]
        for a in (F(1,4),F(3,5)):
            k = len(selected)
            direct = sum((1-a)**sum((m&x).bit_count()%2 for m in selected) for x in range(16))/16
            dual = F(0)
            for bits in range(1<<k):
                mask = 0
                for j,m in enumerate(selected):
                    if bits>>j & 1:
                        mask ^= m
                if not mask:
                    dual += (a/(2-a))**bits.bit_count()
            transform = (1-a/2)**k*dual
            assert direct == transform >= max((1-a/2)**k,F(1,2**basis(selected)))
            tests += 1
    return tests


def conditioned_path(seed, dirty):
    """Simulate the indicated conditional opportunity law; keep every remaining true mark."""
    lift = FoldedLift(seed)
    if not dirty:
        lift.frames = lift.frames[:2]*2
    # In the common frame every comparison fails: switch one endpoint per negative row.
    x = 0
    for j in range(30,60,2):
        x |= ((1<<lift.clones)-1)<<lift.offsets[abs(lift.frames[0][j])]
    seen = set()
    updates = []
    for t in range(4):
        kept = []
        closed = old_wrong = 0
        for j in open_positions(lift.pivots,PENALTY,lift.rng):
            frame = lift.frames[j//lift.copies]
            left,right = divmod(j%225,15)
            bits = [frame[k]<0 for k in (2*left,2*left+1,30+2*right,31+2*right)]
            if sum(bits)%2 == 0:
                closed += 1
                continue
            seen.add(j)
            mask,target = lift.equation(j,j%225)
            assert target == 0
            if (x&mask).bit_count()%2 == 0:
                kept.append(mask)
            else:
                old_wrong += 1
        fair = lift.rng.getrandbits(lift.names)
        delta = linear_solve((m,(m&fair).bit_count()%2) for m in kept)
        x = fair^delta
        s,r = moments(lift,x)
        updates.append((closed,old_wrong,len(kept),basis(kept),float(s),float(r)))
    full = ordinary_score(lift,x,seen,seed+291)
    assert dirty or updates[0][2] == 0
    return updates,full,16*full<45*lift.pivots


if __name__ == "__main__":
    print("statewise and worst-start costs, exponent and fair-start guards",constants(),flush=True)
    print("exact signed drift and literal compatible fills",literal_drift(),flush=True)
    print("exact transforms for the eligible witness errors",eligible_error_transform(),flush=True)
    for seed,dirty in ((4091,False),(4919,True)):
        print("four true conditional updates, original-degree native score",seed,dirty,
              conditioned_path(seed,dirty),flush=True)
