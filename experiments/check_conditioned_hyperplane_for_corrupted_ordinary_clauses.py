"""Exact local and finite rounding tests, support exchanges, and complete physical readouts."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from certified_moment_bounds_for_edited_ordinary_clauses import anonymous_result, numbered_result, uniform_word
from check_recover_old_clauses_from_robust_reprints import print_rows
from check_rounding_adversarial_tables_on_one_ternary_support import psd
from conditioned_hyperplane_for_corrupted_ordinary_clauses import (
    conditioned_gram, connecting_rows, decoded_word, embed_hard_rows, gauge_positive,
    sparse_subset, strict_score, sufficient_parameters,
)
from hidden_population_symmetry_and_literal_majority import majority_result
from mixed_nae_rounding_at_the_original_clause_cutoff import conditional_mixed_word, rounded_word
from native_reprint_of_robust_matching_losses import raw_parity_rows, reprinted_clauses
from regular_path_scopes_for_adversarial_ternary_clauses import coupled_clauses
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import loss


RECEIVED = ((-2,3,-4),(1,5,6),(-3,-4,-6),(-1,2,3),(2,-5,6),
            (1,4,-6),(-1,-3,5),(2,-3,-5),(4,-5,-6),(-3,4,5))


def local_controls():
    laws = 0
    for bars in combinations(range(12), 7):
        cuts = (-1, *bars, 12)
        hist = tuple(b-a-1 for a,b in zip(cuts, cuts[1:]))
        for forbidden in range(8):
            signs = [[1, *[(-1)**((w ^ forbidden) >> i & 1) for i in range(3)]]
                     for w in range(8)]
            cross = [sum(h*(s[0]+s[j])*(s[k]+s[l]) for h,s in zip(hist,signs))
                     for j,k,l in ((1,2,3),(2,1,3),(3,1,2))]
            assert max(0, *cross) <= 4*hist[forbidden]
            false = [sum(h for h,s in zip(hist,signs) if s[i]==1) for i in (1,2,3)]
            assert min(false)**3 <= prod(false)
            laws += 1
    # A perfect local OR distribution with four orthogonal signed vectors.
    support = (1,2,4,7)
    assert all(sum((-1)**((w & s).bit_count()) for w in support)==0 for s in (1,2,4,3,5,6))
    # Exactly one true literal makes independent rounding fail with probability 8/27.
    assert F(2,3)**3 == F(8,27)
    for q in (F(0), F(1,2), F(7,10), F(749,1000), F(3,4)-F(1,1<<20)):
        density = F(9,2)
        t, beta, lam, gap = sufficient_parameters(q, density)
        a = (1-q)*gap/8
        assert 48*density/t+36*beta <= a**12
        assert (1+q)*lam+a**6/4 < a**6
        assert q/8+a/(1-q)+lam+3*gap/8 < F(3,32)
    return laws


def conditioned_controls():
    rng = Random(329405)
    comparisons = 0
    empty = 0
    n = 6
    for _ in range(12):
        words = rng.choices(range(1 << n), k=8)
        def moment(s, sample):
            return F(sum((-1)**((s & w).bit_count()) for w in sample), len(sample))
        mu = {s: moment(s, words) for s in range(1 << n)}
        for size in range(3):
            for pins in combinations(range(n), size):
                for bits in range(1 << size):
                    compatible = [w for w in words if all((w >> i & 1)==(bits >> j & 1)
                                                           for j,i in enumerate(pins))]
                    gram = conditioned_gram(mu, n, pins, bits)
                    if not compatible:
                        assert gram is None
                        empty += 1
                        continue
                    indices = [0]+[1 << i for i in range(n)]
                    assert gram == [[moment(a ^ b, compatible) for b in indices] for a in indices]
                    comparisons += (n+1)**2
    # The half-integral slice on seven sites has a PSD degree-six functional.
    n = 7
    mu = {s: (0 if s.bit_count()%2 else prod(F(-j,n-j) for j in range(1,s.bit_count(),2)))
          for s in range(1 << n) if s.bit_count()<=6}
    for pins in combinations(range(n), 2):
        for bits in range(4):
            gram = conditioned_gram(mu,n,pins,bits)
            assert psd(gram) and sum(gram[0][1:])==0
    return comparisons, empty, 4*comb(n,2)


def finite_rounding():
    rng = Random(590283)
    atoms = (-2,-1,-1,0,1,2)
    cases = 0
    for _ in range(35):
        names = (2,4,7,11)
        root = 12
        vectors = {v: tuple(rng.randrange(-2,3) for _ in range(3)) for v in (*names,root)}
        clauses = tuple(tuple(v*rng.choice((-1,1)) for v in rng.sample(names,3)) for _ in range(8))
        bits = conditional_mixed_word(vectors,[(*row,root) for row in clauses],atoms)
        got = loss(clauses,decoded_word(bits,names,root))
        total = sum(loss(clauses,decoded_word(rounded_word(vectors,z),names,root))
                    for z in product(atoms, repeat=3))
        assert got*len(atoms)**3 <= total
        cases += len(atoms)**3
    return cases


def bridge_controls():
    rng = Random(556853)
    counts = 0
    for n in range(5,11):
        names = tuple(range(1,n+1))
        scopes = tuple(combinations(names,3))
        for _ in range(12):
            host = rng.sample(scopes,rng.randrange(1,len(scopes)+1))
            for k in range(n+1):
                sites = sparse_subset(host,names,k)
                assert len(sites)==k
                assert sum(sites.issuperset(e) for e in host)*comb(n,3) <= len(host)*comb(k,3)
                counts += 1
    comparisons = 0
    hard = tuple(coupled_clauses([[0]]))
    gauged = gauge_positive(hard)
    assert 8*sum(min(row)>0 for row in gauged) >= len(hard)
    names = tuple(range(1,10))
    pool = tuple(combinations(names,3))
    marks = 0
    for _ in range(24):
        host = rng.sample(pool,24)
        for pre in (0,2):
            old,received,sites = embed_hard_rows(host,hard,prepaid=pre)
            assert len(old)==len(set(old))==len(received)==24
            assert len({tuple(sorted(map(abs,row))) for row in received})==24
            assert min(min(row) for row in old)>0
            assert 24-len(set(old)&set(host)) <= pre
            edits = 24-sum((Counter(old)&Counter(received)).values())
            assert edits <= 20-pre
            if pre:
                assert 4*edits <= 3*len(old)
            connecting_rows(names,old)
            connecting_rows(names,[tuple(map(abs,row)) for row in received])
            marks += 24-len(set(old)&set(host))
            floor = 24
            for bits in product((0,1),repeat=len(names)):
                word = dict(zip(names,bits))
                original_loss = loss(gauged, dict(zip(range(1,7),(word[v] for v in sites))))
                true = loss(received,word)
                assert true >= original_loss
                if all(word[v] for v in names if v not in sites):
                    assert true == original_loss
                floor = min(floor,true)
                comparisons += 1
            assert floor==1
    assert marks>0
    return counts, comparisons, marks


def received_control():
    names = range(1,7)
    scopes = {tuple(sorted(map(abs,row))) for row in RECEIVED}
    # Seven replacements from a connected positive/retained original on exactly these names.
    spare = [e for e in combinations(names,3) if e not in scopes]
    old = (*RECEIVED[:3], *spare[:7])
    connecting_rows(names,[tuple(map(abs,row)) for row in old])
    assert sum((Counter(old)&Counter(RECEIVED)).values())==3
    candidates = [majority_result(RECEIVED).word, uniform_word(RECEIVED),
                  dict.fromkeys(names,0), dict.fromkeys(names,1)]
    assert [loss(RECEIVED,w) for w in candidates]==[2,1,1,1]
    result = strict_score(RECEIVED,3,pin_budget=0,accuracy=F(1,32),margin=F(1,16),
                          step_limit=2,enumerate_small=False)
    assert result.method=="conditioned hyperplane" and result.iterations==2
    assert result.lower==result.upper==loss(RECEIVED,result.word)==0
    return result.word


def physical_controls():
    lift = RobustMatchingLift(RECEIVED,13)
    opts = dict(solver=strict_score,pin_budget=0,accuracy=F(1,32),margin=F(1,16),
                step_limit=2)
    got,interval,mid = numbered_result(raw_parity_rows(lift),3,**opts)
    assert got.lower==got.upper==0 and mid==sum(interval)/2
    print("numbered rows",4*len(lift.base),got.method,flush=True)
    for dec,unsigned in ((False,True),(True,False)):
        rows = print_rows(reprinted_clauses(lift),2*lift.fibers,dec,89,unsigned)
        answer,interval,mid = anonymous_result(rows,3,**opts)
        assert answer.lower==answer.upper==0 and mid==sum(interval)/2
        print("microscopic rows",4*(25 if dec else 19)*4*len(lift.base),answer.method,flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--physical",action="store_true")
    options = parser.parse_args()
    print("signed local law inequalities",local_controls())
    print("conditioned Gram entries, empty pins, nonclassical Grams",conditioned_controls())
    print("finite projected normal words",finite_rounding())
    print("subset choices, decoded words, protected exchanges",bridge_controls())
    print("seven-replacement received word",received_control())
    if options.physical:
        physical_controls()
