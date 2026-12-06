"""Check the received mask ordering and the original repetition bounds for the signed prism."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from identifying_left_queries_from_opposite_folded_banks import bank_scopes
from odd_sat_prices_on_multiply_signed_scopes import LOG_THREE_HI, LOG_THREE_LO
from optimized_pivot_prices_for_odd_sat_characters import (
    CUTOFF, EXPONENT_STEP, FIRST_EXPONENT, LEVELS, price_error, quiet_fraction_at, reference_price,
)
from projected_clause_labels_on_the_compact_sat_source import tuple_price_enclosure
from recovering_original_clauses_from_repeated_query_evaluations import recover_original


def signed_scope_rules(rows):
    holes = defaultdict(set)
    for row in rows:
        ordered = sorted(row,key=abs)
        holes[tuple(map(abs,ordered))].add(sum((v<0)<<j for j,v in enumerate(ordered)))
    return sorted(holes.items())


def inventory_order(seed):
    """Use true zero-noise endpoint records from each of two selected old copies."""
    old = ((1,-2,3),(-1,2,3))
    raw = encode(old).rows
    rules = signed_scope_rules(raw)
    n,relations,union,dictators,expect = repeated_tables(rules)
    rng = Random(seed)
    tiers,masks = {},{}
    entries = defaultdict(lambda:[set(),set()])
    for w,((indices,_),(selection,lookup)) in enumerate(zip(relations,expect,strict=True)):
        s,t = (v[0] for v in selection)
        if s==t and s[0]%4==1 and s==(s[0],s[0]+1,s[0]+2):
            tiers[w,0] = (s[0]-1)//4
        holes = [min(p[1]) for p in selection]
        domain = sum(1<<(a+8*b) for a,b in product(range(8),repeat=2) if a!=holes[0] and b!=holes[1])
        masks[w,0] = 1
        allowed = [(label,1<<(a+8*b)) for label,(a,b) in lookup.items() if a!=holes[0] and b!=holes[1]]
        assert sum(unit for _,unit in allowed)==domain
        for k,q in enumerate(indices):
            first = sum(bit for label,bit in allowed if label[k])
            assert first and domain^first
            for h,difference in enumerate((first,domain^first)):
                folded = min(difference,domain^difference)
                masks[w,folded] = 1
                entries[q][h].add(((w,0),(w,folded),int(difference!=folded)))
    limit = len(old)*3
    assert sorted(tiers.values())==list(range(limit))
    names = {x:(j+1,rng.randrange(2)) for j,x in enumerate(sorted(masks,key=lambda p:(tiers.get(p,limit),rng.random())))}
    def number(edge):
        left,right,sign = edge
        a,af = names[left]
        b,bf = names[right]
        return (*sorted((a,b)),sign^af^bf)
    signed = {q:tuple(sorted(tuple(sorted(number(e) for e in side)) for side in arms))
              for q,arms in entries.items()}
    banks,scopes = bank_scopes(signed.values())
    assert len(banks)==len(signed) and len(scopes)==len(relations)
    lookup = {bank:j for j,bank in enumerate(banks)}
    rank = {q:lookup[bank] for q,bank in signed.items()}
    numbered = [(tuple(rank[q] for q in cols),words) for cols,words in relations]
    solved = recover_original(numbered,union)
    observed = defaultdict(set)
    for q,(site,_) in dictators.items():
        observed[site].add(abs(solved.bank_literals[rank[q]]))
    for j in range(2):
        zs = [observed[j*n+4*i+3] for i in range(limit)]
        assert all(len(v)==1 for v in zs)
        assert all(max(a)<min(b) for a,b in zip(zs,zs[1:]))
    return len(banks),len(scopes),len(masks),sum(len(a)+len(b) for a,b in signed.values())


def calibration():
    # Every original m-clause prism has a center with this incompatible occurrence fraction.
    w_good = F(13,18_205_000)
    w_all = F(1,827_500)
    w_menu = F(31,50)*w_all
    assert F(159,160)**50<F(99,100)**31
    plain_mean = 28_450_000_000
    fine_mean = 37_075_000_000
    plain = F(101,800)*((LOG_THREE_HI*plain_mean+1)/EXPONENT_STEP+3)/LEVELS
    assert plain<F(3,32)
    quiet = quiet_fraction_at(LOG_THREE_HI*fine_mean)
    optimized = reference_price(quiet)+price_error(10**10,fine_mean,log_upper=LOG_THREE_HI,epsilon=F(1,2**25))
    assert optimized<CUTOFF
    last_plain = plain_mean//w_good
    last_fine = fine_mean//w_good
    lower = min((last_plain+1)*w_all,(last_fine+1)*w_menu)
    assert lower>38_900_000_000
    within = 38_500_000_000
    bad = lower/(lower-within)**2
    assert bad<F(1,4_000_000)
    a = FIRST_EXPONENT+EXPONENT_STEP*(LEVELS-1)
    assert within*LOG_THREE_LO>a+3500
    correlation = bad+F(1,2**99)
    fair = F(27065987806868645,2**58)
    final = fair-(15*correlation+F(200,2**25))/2-F(1,10**9)
    assert final>F(3,32)
    # The worst single-corner profile in the larger menu moves one site per paid pair.
    pop = 50*993000
    d = 31
    near = tuple_price_enclosure((pop-d,0,d),last_plain+1)[0]-F(32,2**25)
    assert near>F(3,32)
    return last_plain,last_fine,float(lower),float(plain),float(optimized),float(near),float(final)


if __name__=="__main__":
    print("True endpoint supports, old-variable order, independent gauges",
          [inventory_order(seed) for seed in (525161,525162)],flush=True)
    print("Registered repetitions, optimized lower mean and both native prices",calibration(),flush=True)
