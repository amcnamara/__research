"""Delayed comparator exclusion and a signed original-degree physical control."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from affine_heat_bath_on_received_signed_marks import PENALTY
from check_consecutive_fills_on_the_shared_scope_folded_sat_family import local_kernel
from check_full_conditional_polarization_at_a_retained_folded_sat_core import core_rows, contradiction
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_recent_clone_histories_on_one_folded_sat_trajectory import mask_of
from check_same_trajectory_hitting_prices_for_near_odd_folded_sat_marks import basis
from check_two_word_flux_at_folded_sat_polarization import log_bounds
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from first_polarized_fill_on_received_folded_socket_marks import affine_step


def delayed_prices():
    a = F(2,5)
    half = F(1,2)
    rows = [(7,0),(7,1),(28,1),(56,0),(56,1)]
    laws = [local_kernel(rows,6,x,a) for x in range(64)]
    checked = 0
    for old,prior in enumerate(laws):
        for h in range(64):
            bad = [(m,b) for m,b in rows if (m&h).bit_count()%2 != b]
            witnesses = [(m,b) for m,b in bad if m in (7,56)]
            assert len(witnesses)==2 and witnesses[0][0]&witnesses[1][0]==0
            roots = [0,5]
            assert all(sum(bool(m&(1<<i)) for m,b in rows)==2 for i in roots)
            # The two isolated root events use independent first-step coins.
            p = half*(1-a)**2*a
            no = sum(prob*(1-a)**sum((m&x).bit_count()%2==b for m,b in witnesses)
                     for x,prob in prior.items())
            assert no <= (1-p)**2
            checked += 1
    beta = -log_bounds(PENALTY)[0]
    assert beta*DEGREE < 210*log_bounds(F(2))[0]
    p0 = F(150,DEGREE)
    assert 1+16*DEGREE**2 < 2**48
    assert -2*log_bounds(1-2*p0)[0]/(1-PENALTY) < 5
    return checked,p


def product_probe_controls():
    rows = [(7,0),(7,1),(28,1),(56,0),(56,1)]
    checked = 0
    for a,old in product((F(1,3),F(3,5)),(0,1,7,15,30,33,62,63)):
        expected = (1-a)**2*a/2
        for left,right in product(range(2),repeat=2):
            law = Counter()
            for flags in range(1<<len(rows)):
                prob = a**flags.bit_count()*(1-a)**(len(rows)-flags.bit_count())
                kept = [m for j,(m,b) in enumerate(rows)
                        if flags>>j&1 and (m&old).bit_count()%2==b]
                solutions = [x for x in range(64) if all(not ((x^old)&m).bit_count()%2 for m in kept)]
                root_free = (not(flags&3),not(flags&24))
                for x in solutions:
                    ready = (root_free[0] and (x&7).bit_count()%2==left,
                             root_free[1] and (x&56).bit_count()%2==right)
                    for next_coins in range(4):
                        result = tuple(bool(next_coins>>i&1) and val for i,val in enumerate(ready))
                        weight = a**next_coins.bit_count()*(1-a)**(2-next_coins.bit_count())
                        law[result] += prob*weight/len(solutions)
            assert all(law[z]==expected**sum(z)*(1-expected)**(2-sum(z))
                       for z in product((False,True),repeat=2))
            checked += len(law)
    return checked


def temporal_cores(seed,steps):
    lift = FoldedLift(seed)
    x = prior = lift.rng.getrandbits(lift.names)
    seen = set()
    records = []
    words = [x]
    equation = lift.equation
    for _ in range(steps):
        rows = {}
        def observe(j,address):
            m,b = equation(j,address)
            if (m&x).bit_count()%2==b:
                rows[j] = m,b
            return m,b
        lift.equation = observe
        y,_ = affine_step(lift,x,prior,seen)
        assert all((m&y).bit_count()%2==b for m,b in rows.values())
        records.append(rows)
        prior,x = x,y
        words.append(x)
    outcomes = []
    for window in range(2,steps+1):
        union = {}
        for rows in records[:window]:
            union.update(rows)
        labels = sorted(union)
        masks = [union[j][0] for j in labels]
        vertices,kept = core_rows(masks,lift.names)
        core = [(labels[i],*union[labels[i]]) for i in sorted(kept)]
        disjoint = []
        while True:
            traced = contradiction(core)
            if not traced:
                break
            cert = set(traced)
            m,b = 0,0
            for j in cert:
                raw,sign = union[j]
                m ^= raw
                b ^= sign
            assert not m and b==1
            if window==3:
                assert cert.difference(records[0],records[1])
                assert cert.difference(records[1],records[2])
            disjoint.append(len(cert))
            core = [r for r in core if r[0] not in cert]
        if window==2:
            assert not disjoint and all((m&words[1]).bit_count()%2==b for m,b in union.values())
        outcomes.append((window,len(union),len(vertices),len(kept),disjoint))
    return outcomes


def finite_sign_controls():
    tests = 0
    for offset in range(16):
        words = [x | ((x^offset)<<4) for x in range(16)]
        satisfying = [w for w in words if (w&15).bit_count()%2==0
                      and (w>>4).bit_count()%2==1]
        assert len(satisfying)==8*(offset.bit_count()%2)
        tests += len(words)
    # K4,4 gives eight distinct quartets, with at most one common raw site per pair.
    # The four differences of its bipartite endpoints are the four types.
    scopes = [tuple(4*i+j for j in range(4)) for i in range(4)]
    scopes += [tuple(4*i+j for i in range(4)) for j in range(4)]
    assert all({(e%4-e//4)%4 for e in row}==set(range(4)) for row in scopes)
    assert all(len(set(r)&set(s))<=1 for j,r in enumerate(scopes) for s in scopes[:j])
    masks = [mask_of(s) for s in scopes]
    assert basis(masks)==7
    hist = Counter()
    for x in range(1<<16):
        misses = sum(((x&m).bit_count()%2)!=(j==0) for j,m in enumerate(masks))
        hist[misses] += 1
    assert min(hist)==1 and hist[1]==8*2**9
    return tests,sorted(hist.items())


def original_degree_opposed_pairs():
    lift = FoldedLift(463401)
    counters = [Counter(),Counter()]
    inspected = 0
    for j in range(0,lift.pivots,225):
        mask,target = lift.equation(j,0)
        counters[target][mask] += 1
        inspected += 1
    paired = sum(min(n,counters[1][m]) for m,n in counters[0].items())
    native = coherent_misses = 0
    for block,frame in enumerate(lift.frames):
        false = [frame[j]>0 and frame[j+1]>0 for j in range(0,60,2)]
        native += min(sum(false[:15]), sum(false[15:]))*lift.copies
        start = block*lift.copies
        for addr in range(225):
            p,q = divmod(addr,15)
            slots = (2*p,2*p+1,30+2*q,31+2*q)
            target = 1^int(sum(frame[j]<0 for j in slots)%2)
            first = (addr-start)%225
            coherent_misses += target*(1+(lift.copies-1-first)//225)
    assert native == 0 and 10000 < paired <= coherent_misses < lift.pivots
    return lift.pivots,inspected,paired,coherent_misses,native


if __name__ == "__main__":
    print("two-step costs with the comparator fixed at the earlier state",delayed_prices())
    print("exact embedded product probabilities with a linking row",product_probe_controls())
    print("opposed orientations and distinct four-site raw loss histogram",finite_sign_controls())
    print("original pivots, inspected address-zero rows, physical pairs, coherent errors and native loss",
          original_degree_opposed_pairs())
    print("distinct historical addresses, core and disjoint odd dependencies",
          temporal_cores(2680,5))
