"""Verify actual tripartite words, and the sharp degree-nine majority-pin guarantee."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from check_signed_literal_votes_on_matching_error_sources import literal_loss, match_all_types
from rounding_one_shore_of_binary_residuals import degree_bound, round_shore
from signed_literal_votes_on_matching_error_sources import (
    MajorityParityRepair, balanced_layer_corner, linear_type_fixture, switched_corners)


def small_trials():
    rng = Random(1650)
    checks = 0
    for _ in range(90):
        rows = [(i*rng.choice((-1,1)),j*rng.choice((-1,1)))
                for i,j in product(range(1,5),range(5,10)) if rng.randrange(3)]
        word, mean = round_shore(rows)
        actual = sum(word[abs(a)] == (a<0) and word[abs(b)] == (b<0) for a,b in rows)
        best = []
        for left in range(16):
            selected = [b for a,b in rows if (left >> (abs(a)-1) & 1) == (a<0)]
            best.append(sum(min(selected.count(i), selected.count(-i)) for i in range(5,10)))
        degree = max(Counter(abs(b) for _,b in rows).values())
        assert actual <= mean == F(sum(best), 16) <= degree_bound(len(rows), degree)
        checks += len(best)
    return checks


def printed_vote_fixture():
    half = 67
    typed = list(linear_type_fixture(half,33,31))
    assigned = Counter()
    masks = []
    for _, typ, _ in typed:
        masks.append(balanced_layer_corner(typ.bit_count()%2, assigned[typ]//half))
        assigned[typ] += 1
    errors = match_all_types(typed, half)
    rng = Random(992571)
    switch = rng.getrandbits(6*half)
    scores = []
    native_rows = 0
    for assignment in (None, masks):
        rows = switched_corners(typed, errors, switch, rng, relative_masks=assignment)
        model = MajorityParityRepair(rows)
        center = model.literal_vote(rng)
        assert model.passing_word(rng) is None
        frame = []
        best_word, best_score = None, len(rows)+1
        for complement in (0,1):
            pin = center if not complement else ~center
            for shore in range(3):
                residual = [tuple(lit for j,lit in enumerate(row) if j != shore) for row in rows
                            if (pin >> (abs(row[shore])-1) & 1) == (row[shore]<0)]
                pinned = sum((1 << i) & pin for i in range(2*half*shore,2*half*(shore+1)))
                for ordered in (residual, [r[::-1] for r in residual]):
                    word, mean = round_shore(ordered)
                    raw = pinned | sum(b << (i-1) for i,b in word.items())
                    value = literal_loss(rows,raw)
                    assert value <= mean and 32*value < 3*len(rows)
                    frame.append(value)
                    if value < best_score:
                        best_word, best_score = raw, value
        for decorated in (False,True):
            native_rows += realize_source_word(rows,best_word,decorated)
        scores.append(frame)
    assert scores == [[75,364,523,514,17,77,27,27,17,17,23,23],
                      [970,966,951,1017,943,947,1077,1083,1100,1094,1089,1087]]
    return scores, native_rows


def sharp_family(degree, copies, check_pairs=False):
    m = 1 << degree
    right_start = m+degree*copies+1
    extra = right_start+m*copies
    votes = Counter()
    rows = 0
    seen = set()
    def score(pin, left, right, original, pinned):
        nonlocal rows
        if check_pairs:
            for pair in ((abs(pin),abs(left)),(abs(pin),abs(right)),(abs(left),abs(right))):
                assert pair not in seen
                seen.add(pair)
        votes[abs(pin)] += 1 if pin<0 else -1
        rows += 1
        return (not any((lit>0)==bit for lit,bit in zip((pin,left,right), original)),
                not any((lit>0)==bit for lit,bit in zip((pin,left,right), pinned)))
    # At the first test word all pins equal one. At the pinned test all pins and
    # left bits equal zero; pick the optimal right bit independently in each star.
    original_loss = pinned_loss = 0
    split = (1 << (degree//2))-1
    for copy in range(copies):
        for a in range(m):
            selected = (m-1)^a
            zeros = (selected & split).bit_count()
            ones = (selected & ~split).bit_count()
            for i in range(degree):
                p = 1+(a+i)%m
                x = (m+1+copy*degree+i)*(-1 if (a>>i & 1) else 1)
                y = (right_start+copy*m+a)*(1 if i<degree//2 else -1)
                u,v = score(p,x,y,(1,0,0),(0,0,int(ones<zeros)))
                original_loss += u
                pinned_loss += v
    for p in range(1,m+1):
        for _ in range(degree*copies+1):
            u,v = score(-p,extra,extra+1,(1,1,1),(0,0,0))
            original_loss += u
            pinned_loss += v
            extra += 2
    assert original_loss == 0 and set(votes.values()) == {1}
    # Enumerate all first-shore words of a component, optimizing every right site.
    for w in range(m):
        value = 0
        for a in range(m):
            selected = (m-1)^(w^a)
            value += min((selected & split).bit_count(),(selected & ~split).bit_count())
        assert value*copies == pinned_loss == degree_bound(degree*m*copies,degree)
    return rows, pinned_loss


if __name__ == '__main__':
    print('enumerated fair-shore completions', small_trials(), flush=True)
    print('source scores and realized bare/decorated rows', printed_vote_fixture(), flush=True)
    cases = [(d, sharp_family(d,10,check_pairs=True)) for d in (9,10)]
    assert 32*cases[0][1][1] < 3*cases[0][1][0]
    assert 32*cases[1][1][1] >= 3*cases[1][1][0]
    print('sharp degree, original row count and pinned optimum', cases)
