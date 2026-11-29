"""Exact controls for sparse marked Gaussian blocks, affine pin menus and true native losses."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_exterior_names_changed_by_parity_observations import AffineRows, low_forms, star_family
from check_native_zero_loss_moments_on_regular_sat_lifts import finite_moments, padded_petersen
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_signs_from_averaged_parity_transcripts import AveragedExteriorPins, draw_printed_word


def correlation_blocks():
    rng = Random(193509)
    matrices = comparisons = retained_bounds = 0
    for n in range(3, 10):
        for _ in range(15):
            rank_cost = [0]*n
            inclusions = [0]*n
            corr = [[0]*n for _ in range(n)]
            cost = total = 0
            for _ in range(12):
                support = rng.sample(range(n), rng.randrange(n+1))
                weight = rng.randrange(1, 8)
                signs = {i: rng.choice((-1, 1)) for i in support}
                total += weight
                cost += weight * len(support)**2
                for i in range(n):
                    corr[i][i] += weight
                for i in support:
                    inclusions[i] += weight
                    rank_cost[i] += weight * len(support)
                    for j in support:
                        if i != j:
                            corr[i][j] += weight*signs[i]*signs[j]
            marked = [row.copy() for row in corr]
            for i in range(n):
                marked[i][i] -= total-inclusions[i]
                assert sum(map(abs, marked[i])) <= rank_cost[i]
            assert sum(rank_cost) == cost
            for epsilon in (F(1,8), F(1,4), F(2,3)):
                kept = [i for i in range(n) if rank_cost[i]*epsilon*n <= cost]
                assert n-len(kept) <= epsilon*n
                for _ in range(12):
                    v = {i: rng.randint(-3, 3) for i in kept}
                    quadratic = sum(marked[i][j]*v[i]*v[j] for i in kept for j in kept)
                    assert 0 <= quadratic*epsilon*n <= cost*sum(x*x for x in v.values())
                    retained_bounds += 1
            for signs in product((-1,1), repeat=n):
                full = sum(corr[i][j]*signs[i]*signs[j] for i in range(n) for j in range(n))
                part = sum(marked[i][j]*signs[i]*signs[j] for i in range(n) for j in range(n))
                assert part >= 0 and full == part + n*total-sum(inclusions)
                comparisons += 1
            matrices += 1
    delta = F(44390042645669,288230376151711744)
    D = 3571320
    assert F(77*D,48*60*(100*D)**64) < (delta/32)**2/4
    return matrices, comparisons, retained_bounds


def separated_fibers():
    blocks, rows, ext = star_family(4, 2)
    signs = [i % 3 == 0 for i in range(len(rows))]
    original = AffineRows(rows, signs)
    forms = low_forms(ext)
    assert all(original.reduce(q)[0] for q in forms)
    counts = Counter()
    for size in range(1, 5):
        for pins in combinations(ext, size):
            if any(len(set(pins) & set(block)) > 1 for block in blocks):
                continue
            named = [1 << i for i in pins]
            for bits in product((0,1), repeat=size):
                law = AffineRows(rows+named, signs+list(bits))
                assert len(law.pivots) == len(original.pivots)+size
                word = sum(b << i for i,b in zip(pins,bits))
                pin_mask = sum(named)
                for q in forms:
                    key, phase = law.reduce(q)
                    assert (key == 0) == (q & ~pin_mask == 0)
                    if key == 0:
                        assert phase == (q & word).bit_count() % 2
                    counts["moments"] += 1
                counts["branches"] += 1
            counts["sets"] += 1
    return dict(counts)


def honest_stopped_records():
    blocks, rows, ext = star_family(3, 2)
    signs = [int(i % 3 == 1) for i in range(len(rows))]
    words = [x for x in range(1 << (max(ext)+1))
             if all((row & x).bit_count() % 2 == b for row,b in zip(rows,signs))]
    forms = low_forms(ext)
    rng = Random(4001)
    leaves = zeros = tests = 0
    for _ in range(36):
        queue = [(words,0)]
        partitions = []
        while queue:
            fiber,depth = queue.pop()
            if depth == 4 or depth > 0 and rng.randrange(4) == 0:
                partitions.append(fiber)
                continue
            query = rng.choice(rows if rng.randrange(3) == 0 else forms)
            for sign in range(2):
                child = [x for x in fiber if (query & x).bit_count() % 2 == sign]
                if child:
                    queue.append((child,depth+1))
                else:
                    zeros += 1
        assert sum(map(len,partitions)) == len(words)
        for q in forms:
            honest = sum(F(len(part),len(words)) *
                         F(sum((-1)**((q & x).bit_count() % 2) for x in part),len(part))
                         for part in partitions)
            assert honest == 0
            tests += 1
        leaves += len(partitions)
    assert zeros
    return leaves, zeros, tests


def affine_records_and_native():
    rows = padded_petersen()
    model, moments = finite_moments(rows)
    exterior = {abs(x) for row in rows for x in row[1:]}
    guide = dict.fromkeys(exterior, 0)
    rng = Random(17027)
    signed_guide = {v: rng.randrange(2) for v in exterior}
    tests = atoms = 0
    for cap, activity in ((0,1), (2,F(1,3)), (4,1), (7,F(2,5))):
        avg = AveragedExteriorPins(rows, signed_guide, cap, activity)
        singles = defaultdict(F)
        pairs = defaultdict(F)
        rank = mass = F(0)
        for weight, record in avg.records():
            mass += weight
            rank += weight*len(record)
            for i, bit in record.items():
                singles[i] += weight*(-1)**bit
            for i,j in combinations(sorted(record), 2):
                pairs[i,j] += weight*(-1)**(record[i]^record[j])
            atoms += 1
        assert mass == 1 and rank <= activity*cap and not any(singles.values())
        assert rank == activity*F(cap*len(guide), len(avg.classes)*avg.q)
        for i,j in combinations(sorted(guide), 2):
            assert pairs[i,j] == avg.entry(i,j)
            tests += 1

    # Degree four suffices to inspect the individual two-pin numerators used here.
    # We test these low entries directly, without claiming higher conditioned PSD.
    avg = AveragedExteriorPins(rows, guide, 2)
    within = [(a,b) for block in avg.classes for a,b in combinations(block,2)]
    checked = 0
    for a,b in rng.sample(within, 12):
        first, second = model.bit[a], model.bit[b]
        for i,j in combinations(sorted(exterior), 2):
            q = model.bit[i] ^ model.bit[j]
            for sa,sb in ((1,1), (1,-1), (-1,1), (-1,-1)):
                value = (moments.get(q,0) + sa*moments.get(q^first,0)
                         + sb*moments.get(q^second,0) + sa*sb*moments.get(q^first^second,0))
                assert value == (sa*sb if {a,b} == {i,j} else 0)
                checked += 1
    totals = []
    for decorated in (False, True):
        _,_,blocks = print_native(rows,decorated)
        printed, mapping = transformed([r for group in blocks for r in group], rng)
        observed = {abs(mapping[v]): int(mapping[v] < 0) for v in exterior}
        for _ in range(3):
            word, loss = draw_printed_word(printed, observed, 4, F(2,3), rng)
            assert len(word) == len({abs(v) for row in printed for v in row})
            assert literal_score(printed, word) == loss
            totals.append((len(printed),loss))
    return atoms, tests, checked, len(avg.classes), totals


def beta_binomial_control():
    # Choose adjacent mask sizes to make the averaged common correlation exactly 1/2.
    # The conditional plus probability Phi(Z) is then uniform, so every bin has mass 1/(n+1).
    results = []
    for n in (16, 32, 64, 128, 256):
        a = next(j for j in range(1,n+1) if 2*j*(j-1) >= n*(n-1))
        lo, hi = F((a-1)*(a-2), n*(n-1)), F(a*(a-1), n*(n-1))
        weight = (F(1,2)-lo)/(hi-lo)
        assert 0 <= weight <= 1 and (1-weight)*lo+weight*hi == F(1,2)
        cap = n//32
        def first(m):
            # Pins point either to the guide or its negative; others are independent.
            total = sum(comb(n-m,k) for k in range(cap+1) if k <= n-m)
            total += sum(comb(n-m,k) for k in range(max(0,cap-m+1)) if k <= n-m)
            return F(total,2**(n-m+1))
        draw_first = (1-weight)*first(a-1) + weight*first(a)
        gaussian = F(cap+1,n+1)
        assert gaussian > draw_first
        assert sum(F(1,n+1) for _ in range(n+1)) == 1
        results.append((n,a,gaussian,float(draw_first)))
    return results


if __name__ == "__main__":
    print("Positive marked matrices, sign forms, trimmed quadratic bounds", correlation_blocks())
    print("Separated signed exterior fibers", separated_fibers())
    print("Honest adaptive leaves, zero children, recovered exterior moments", honest_stopped_records())
    print("Affine records, pair entries, truncated two-pin entries, colors, complete native draws",
          affine_records_and_native())
    print("Size, maximal pin rank, averaged Gaussian mass, draw-first mass", beta_binomial_control())

