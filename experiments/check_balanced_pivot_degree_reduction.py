"""Folded PCP queries, balanced binomial prices and literal private-star compilation."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from balanced_pivot_degree_reduction import (
    common_price, compiled_sections, conditional_loss, section_layout, section_rows, trimmed_stars,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word


def folded_controls(rng):
    count = 0
    for rounds in (1,2):
        domain = [y for y in range(1<<(3*rounds))
                  if all((y>>(3*j)) & 7 for j in range(rounds))]
        mask = (1<<len(domain))-1
        projections = [sum(((y>>(3*j))&1)<<j for j in range(rounds)) for y in domain]
        assert set(projections) == set(range(1<<rounds))
        for f in range(1<<(1<<rounds)):
            forced = sum(((f>>x)&1)<<i for i,x in enumerate(projections))
            first = range(mask+1) if rounds == 1 else [rng.getrandbits(len(domain)) for _ in range(3)]
            for g1 in first:
                noise = range(mask+1) if rounds == 1 else [0,mask]+[rng.getrandbits(len(domain)) for _ in range(7)]
                for random_flips in noise:
                    g2 = g1 ^ (forced | random_flips)
                    assert not (forced & g1 & g2)
                    rep1,rep2 = min(g1,mask^g1),min(g2,mask^g2)
                    if rep1 == rep2:
                        if (g1==rep1) == (g2==rep2):
                            assert f == 0
                        else:
                            assert g1 ^ g2 == mask
                    count += 1
    return count


def convex_controls():
    tests = 0
    for n in range(1,16):
        prices = [common_price(n,F(i,64)) for i in range(65)]
        for a,b,c in zip(prices,prices[1:],prices[2:]):
            assert 0 <= b-a <= F(1,64) and c-b >= b-a
            tests += 1
        # Laurent-polynomial coefficients of the characteristic function of X-Y.
        for p in (F(1,5), F(1,2), F(3,4)):
            q = p*(1-p)
            law = Counter({0:F(1)})
            for _ in range(n):
                new = Counter()
                for k,weight in law.items():
                    new[k-1] += q*weight
                    new[k] += (1-2*q)*weight
                    new[k+1] += q*weight
                law = new
            absolute = sum(abs(k)*weight for k,weight in law.items())
            assert common_price(n,p) == p/2 - absolute/(4*n)
    slack = F(1,1<<25)
    threshold = F(3,32)*(1+F(1,960))
    assert common_price(15,F(1,4))-100*slack > threshold
    assert common_price(15,F(1,4)-72*slack)-10*slack > threshold
    return tests, float(common_price(15,F(1,4))-100*slack-threshold)


def old_trim_controls(rng):
    cases = 0
    for _ in range(98):
        rows = []
        for pivot in (1,2,3):
            for _ in range(rng.randrange(1,8)):
                a,b = rng.sample((4,5,6,7),2)
                rows.append((pivot*rng.choice((1,-1)),a*rng.choice((1,-1)),b*rng.choice((1,-1))))
        balanced,deleted = trimmed_stars(rows)
        rem = [(p if side==0 else -p,a,b) for p,groups in balanced.items()
               for side,pairs in enumerate(groups) for a,b in pairs]
        full_min = len(rows)
        kept_min = len(rem)
        for values in product((0,1),repeat=7):
            word = dict(enumerate(values,1))
            full,kept = literal_score(rows,word),literal_score(rem,word)
            assert 0 <= full-kept <= deleted
            full_min,kept_min = min(full_min,full),min(kept_min,kept)
            cases += 1
        assert 8*full_min <= len(rows)-deleted
        assert full_min-deleted <= kept_min <= full_min
    return cases


def compiled_controls(rng):
    balanced,_ = trimmed_stars([(1,2,3),(-1,-2,-3)])
    starts = section_layout(balanced,4)
    sections = list(compiled_sections(balanced,1,4,1))
    assert len(sections)==24
    scores = 0
    for bits in product((0,1),repeat=8):
        exterior = dict(enumerate(bits,1))
        capped = sum(conditional_loss(rows,exterior) for _,_,rows in sections)
        direct = sum(min(literal_score(rows,{**exterior,p:b}) for b in (0,1))
                     for _,p,rows in sections)
        assert capped == direct
        # Count the with-replacement and injection distributions directly.
        all_demands = 0
        injective = 0
        for a,b,c,d in product(range(4),repeat=4):
            critical = (1-bits[a])*(1-bits[4+b])*bits[c]*bits[4+d]
            all_demands += critical
            injective += critical * (len({a,b,c,d})==4)
        pa,pb = F(sum(bits[:4]),4),F(sum(bits[4:]),4)
        assert F(all_demands,4**4) == pa*pb*(1-pa)*(1-pb)
        assert injective == capped
        scores += len(sections)*2
    assert starts == {2:1,3:5}
    # An asymmetric cloud weight fixture must track the original sizes, up to the ceiling.
    sizes = [1,2,5,9]
    scale = 1 << 20
    for n in (1,2,3,15):
        c = scale * max(sizes)**(2*n-1)
        for s in sizes:
            unit=s**(2*n-1)
            mass=s**(2*n)*((c+unit-1)//unit)
            assert c*s <= mass <= c*s*(1+F(1,scale))
    native = 0
    for half in (1,3,15):
        old = []
        for _ in range(half):
            old.extend(((1,2,3),(-1,2,-3)))
        groups,_ = trimmed_stars(old)
        total_clones = 4*half
        starts = section_layout(groups,total_clones)
        literal = []
        for sample in range(3):
            indices=list(range(total_clones))
            rng.shuffle(indices)
            chosen=[rng.choice(groups[1][side]) for side in (0,1) for _ in range(half)]
            literal.extend(section_rows(chosen,indices,starts,2*total_clones+sample+1))
        for _ in range(4):
            word={abs(v):rng.randrange(2) for row in literal for v in row}
            for j in range(3):
                rows=literal[2*half*j:2*half*(j+1)]
                p=abs(rows[0][0])
                assert len({abs(v) for row in rows for v in row[1:]})==4*half
                word[p]=min((0,1),key=lambda b: literal_score(rows,{**word,p:b}))
                assert literal_score(rows,word)==conditional_loss(rows,word)
            expected=literal_score(literal,word)
            for decorated in (False,True):
                printed=[r for block in print_native(literal,decorated)[2] for r in block]
                shuffled,names=transformed(printed,rng)
                full=lift_named_word(literal,word,decorated)
                actual={abs(v):full[k]^(v<0) for k,v in names.items()}
                assert literal_score(shuffled,actual)==expected
                native+=len(printed)
    return scores,native


def main():
    rng=Random(202611290657)
    print("Folded proper-query checks",folded_controls(rng))
    print("Exact convex prices and net mixed margin",convex_controls())
    print("Trimmed literal word comparisons",old_trim_controls(rng))
    print("Explicit injection rows and both native printers",compiled_controls(rng))


if __name__ == "__main__":
    main()
