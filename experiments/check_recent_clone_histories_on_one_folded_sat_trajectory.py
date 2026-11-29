"""Fixed-layout refresh, history-table ranks, and edits at genuine prototype entrances."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import ceil

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_consecutive_fills_on_the_shared_scope_folded_sat_family import local_kernel
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_same_trajectory_hitting_prices_for_near_odd_folded_sat_marks import basis
from check_two_word_flux_at_folded_sat_polarization import log_bounds
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from first_polarized_fill_on_received_folded_socket_marks import affine_step, moments, score_at_stop


def fixed_prices():
    cap = ceil(F(7, 100)*DEGREE)
    a = 1-PENALTY
    late = a-120*F(1208,1000)/DEGREE
    beta_lo, beta_hi = (-q for q in reversed(log_bounds(PENALTY)))
    price = 4*cap*beta_hi + 4*log_bounds(F(2))[1]
    assert 43 < price < F(87,2) and late > F(99,10**9)
    # The upper tail at the dose cap is below exp(-235) at mean <=.067 D.
    excess = F(3,1000)
    bernstein = excess**2*DEGREE/(2*F(67,1000)+2*excess/3)
    assert bernstein > 235
    # At full degree, a raw coordinate is freshly free with probability >2^-210.
    assert DEGREE*beta_hi < 210*log_bounds(F(2))[0]
    assert 4*cap*beta_lo > 40
    # Tightening the existing rounding leaves an endpoint deficit <10^-8.
    R = 7
    collision = 50*F(5**(R-1)*6**R,16**(8*R-1))
    relative = F(1,10**12)
    lost = 16*(collision+2*relative)/(1-relative)
    assert lost < F(1,10**9)
    return cap, float(late), float(price), float(bernstein), float(lost)


def mask_of(sites):
    return sum(1 << v for v in sites)


def local_history_prices():
    scopes = [((0,1,2,3),0), ((0,1,2,3),1), ((1,2,3,4),1),
              ((0,2,3,4),0), ((0,1,3,4),1)]
    rows = [(mask_of(sites), b) for sites,b in scopes]
    a = F(2,5)
    words = range(32)
    kernel = [local_kernel(rows, 5, x, a) for x in words]
    tests = 0
    smallest = None
    for sites,b in scopes:
        mask = mask_of(sites)
        incident = sum(bool(m&mask) for m,_ in rows)
        floor = (1-a)**incident/16
        patterns = [mask_of(v for i,v in enumerate(sites) if p>>i&1) for p in range(16)]
        one = [{p:sum(prob for y,prob in law.items() if y&mask==p)
                for p in patterns} for law in kernel]
        assert min(prob for row in one for prob in row.values()) >= floor
        for x,first,second in product(words,patterns,patterns):
            if second.bit_count()%2 != b:
                continue
            retained = a*sum(prob*one[y][second] for y,prob in kernel[x].items()
                             if y&mask == first)
            assert retained >= a*floor**2
            smallest = retained if smallest is None else min(smallest,retained)
            tests += 1
    return tests, smallest


def table_rows(scopes, memory):
    alphabet = 1 << memory
    for sites,target in scopes:
        for histories in product(range(alphabet), repeat=4):
            if sum(histories)%2 == target:
                yield mask_of(v*alphabet+h for v,h in zip(sites,histories)), target


def table_rank_tests():
    quartet = ((0,1,2,3),0)
    flipped = (quartet[0],1)
    bridge = ((0,2,4,5),0)
    last = ((1,3,4,5),0)
    detached = ((6,7,8,9),1)
    # The third edge of the 6-type cycle is the sum of its first two.
    # The opposite target on that third edge makes an inconsistent component
    # without putting opposite signs on any one mask.
    menus = [([quartet],4,1), ([quartet,flipped],4,0),
             ([quartet,bridge,last],6,1), ([quartet,bridge,(last[0],1)],6,0),
             ([quartet,flipped,bridge,last,detached],10,1)]
    comparisons = 0
    checks = []
    for scopes,n,consistent in menus:
        base = n-basis(mask_of(s) for s,_ in scopes)
        for memory in (1,2,3):
            rows = list(table_rows(scopes,memory))
            feasible_dim = (n << memory)-basis(m for m,_ in rows)
            assert feasible_dim == base+consistent
            identity = mask_of(j for j in range(n << memory) if j%2)
            assert all((identity&m).bit_count()%2==b for m,b in rows)
            if (n <= 6 and memory == 1) or (n == 4 and memory == 2):
                direct = sum(all((bits&m).bit_count()%2==b for m,b in rows)
                             for bits in range(1 << (n << memory)))
                assert direct == 2**feasible_dim
                comparisons += 1 << (n << memory)
            checks.append((n,memory,len(rows),feasible_dim))
    return checks,comparisons


def distinguishing_windows():
    rows = [(mask_of((v,2,3,4)),b) for v,b in product(range(2),repeat=2)]
    a = F(3,5)
    kernel = [local_kernel(rows,5,x,a) for x in range(32)]
    degree = sum(bool(m&1) for m,b in rows)
    upper = 1-(1-a)**degree/2
    live = [F(1)]*32
    worst = []
    for length in range(1,17):
        live = [sum(prob*live[y] for y,prob in row.items() if (y^(y>>1))&1==0)
                for row in kernel]
        assert max(live) <= upper**length
        if length in (1,4,16):
            worst.append(max(live))
    return worst


def turn_rows(lift, old, seen, prior):
    kept = []
    equation = lift.equation
    def observe(j, address):
        mask,target = equation(j,address)
        if (mask&old).bit_count()%2 == target:
            kept.append(mask)
        return mask,target
    lift.equation = observe
    try:
        new, info = affine_step(lift,old,prior,seen)
    finally:
        lift.equation = equation
    assert len(kept) == info[1]
    return new,kept


def actual_table(lift, history, new, kept, memory):
    n = lift.names
    alphabet = 1 << memory
    address = [(i//lift.clones)*alphabet + sum(((x>>i)&1)<<t
               for t,x in enumerate(reversed(history[-memory:]))) for i in range(n)]
    used = set()
    projected = []
    for mask in kept:
        m = mask
        cells = []
        while m:
            bit = m & -m
            i = bit.bit_length()-1
            used.add(i)
            cells.append(address[i])
            m ^= bit
        assert len(set(cells)) == 4
        projected.append(mask_of(cells))
    def changes(sites):
        counts = defaultdict(Counter)
        for i in sites:
            counts[address[i]][(new>>i)&1] += 1
        return sum(min(c[0],c[1]) for c in counts.values())
    return len(set(address))-basis(projected), changes(range(n)), changes(used)


def first_entrance(seed, expected):
    lift = FoldedLift(seed)
    history = [lift.rng.getrandbits(lift.names)]
    seen = set()
    rounds = []
    for t in range(1,expected+1):
        x = history[-1]
        new,kept = turn_rows(lift,x,seen,history[-2] if len(history)>1 else x)
        s,r = moments(lift,new)
        assert (s>F(1,2500) and 4*r>s) == (t==expected)
        rounds.append([actual_table(lift,history,new,kept,h)
                       for h in range(1,min(3,len(history))+1)])
        history.append(new)
    scores,micro = score_at_stop(lift,history[-1],seen,19233+seed)
    assert (min(scores)*16 < 45*lift.pivots) == (seed==2680)
    return rounds[-1], scores, micro


def long_prototype():
    lift = FoldedLift(2680)
    x = lift.rng.getrandbits(lift.names)
    prior = x
    histories = [(x>>i)&1 for i in range(lift.names)]
    result = []
    seen = set()
    for length in range(2,130):
        prior,x = x,affine_step(lift,x,prior,seen)[0]
        histories = [2*s+((x>>i)&1) for i,s in enumerate(histories)]
        if length in (17,33,65,97,129):
            cells = Counter((i//lift.clones,s) for i,s in enumerate(histories))
            result.append((length,len(cells),max(cells.values())))
    assert result[-1] == (129,512,10)
    return result


if __name__ == "__main__":
    print("dose, late rate, history exponent, dose tail, translation loss",fixed_prices())
    print("two-step probabilities from every old state",local_history_prices())
    print("covered signed tables and literal function counts",table_rank_tests())
    print("exact worst same-type collision probability at one, four and sixteen updates",
          distinguishing_windows())
    for seed,t in ((2680,3),(2685,13)):
        print("first polarized fill, table dimension and raw/constrained edits, both native scores",
              seed, first_entrance(seed,t),flush=True)
    print("observed history classes on 960 genuine-prototype clones",long_prototype())
