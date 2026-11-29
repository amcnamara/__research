"""Exact signed phase means, optimal short-move dimensions and original printed scores."""

from collections import Counter
from fractions import Fraction
from math import comb, log
from random import Random

from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from forest_phase_characters import basis
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from native_affine_component_exposures import component_masks, exposure, minimized_loss, star_banks
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, row_marks
from pricing_native_affine_kernel_phases import kernel_phases, native_mean, sector_means, word_at_mean
from shared_quantum_phases import linear_combination


def independent_prices():
    rng = Random(89374)
    tests = ranks = words = 0
    for n in range(3,9):
        rows = [(rng.choice((-1,1))*(n+i), a*rng.choice((-1,1)), b*rng.choice((-1,1)))
                for i in range(1,4) for a,b in [rng.sample(range(1,n+1),2) for _ in range(6)]]
        banks = star_banks(rows)
        for trial in range(10):
            masks = [rng.randrange(1,1 << n) for _ in range(trial%5)]
            full = [x for x in range(1 << n) if all((x & m).bit_count()%2 == 0 for m in masks)]
            bound = trial % 4
            short, shared = kernel_phases(n,masks,bound)
            assert len(short) == len(basis(x for x in full if x.bit_count() <= bound))
            assert 1 << (len(short)+len(shared)) == len(full)
            origin = rng.randrange(1 << n)
            total = Fraction()
            for _, center, price in sector_means(banks,origin,short,shared):
                samples = [center ^ linear_combination(short,i) for i in range(1 << len(short))]
                assert price == Fraction(sum(minimized_loss(banks,x) for x in samples),len(samples))
                word = word_at_mean(banks,center,short)
                assert word in samples and minimized_loss(banks,word) <= price
                total += price
                tests += len(samples)
                words += 1
            assert total / (1 << len(shared)) == native_mean(banks,origin,(*short,*shared))
            ranks += 1
    return tests,ranks,words


def literal_rings(k, groups):
    """Complement every star, respecting its actual numbered cyclic mark position."""
    if k < 30 or groups < 1:
        raise ValueError("each star needs sixty distinct names")
    width = 2*k*groups
    rows = []
    retained = []
    for g in range(groups):
        for i in range(k):
            observed = [(2*(g*k+(i+off)%k)+1,2*(g*k+(i+off)%k)+2) for off in range(30)]
            # Permute one unmarked row across groups without changing any degree.
            if i == 0:
                first = 2*(((g+1)%groups)*k+2)+1
                observed[2] = (first,first+1)
            mask = sum(1 << (v-1) for pair in observed[:2] for v in pair)
            retained.append(mask)
            for gauge in (1,-1):
                index = len(rows)//30
                pivot = width+index+1
                plus = [observed[0],*observed[2:16]]
                a,b = observed[1]
                minus = [(a,-b),*observed[16:]]
                lp,rp = divmod(index%225,15)
                plus[0],plus[lp] = plus[lp],plus[0]
                minus[0],minus[rp] = minus[rp],minus[0]
                for signed, side in ((pivot,plus),(-pivot,minus)):
                    rows.extend((signed,gauge*a,gauge*b) for a,b in side)
    return width,rows,retained


def connected_controls():
    value = Fraction(sum(min(i,j)*comb(15,i)*comb(14,j) for i in range(16) for j in range(15)),2**29)
    assert value == Fraction(827655853,134217728)
    results = []
    for k, groups in ((30,1),(31,1),(30,2),(30,3)):
        width,rows,retained = literal_rings(k,groups)
        pivots = {abs(p) for p,_,_ in rows}
        signs = Counter(v for _,a,b in rows for v in (a,b))
        assert set(signs.values()) == {30}
        marks = row_marks(rows,compiled=True,designation=pivots)
        real = MarkedComparisons(rows,marks,pivots)
        assert tuple(real.sampler.names) == tuple(range(1,width+1))
        assert tuple(real.ordered) == tuple(pair for row in retained for pair in ((row,0),(row,0)))
        assert sorted(m.bit_count() for m in component_masks(width,retained)) == [2*k]*groups
        short, shared = kernel_phases(width,retained)
        assert len(short) == k*groups and len(shared) == groups
        banks = star_banks(rows)
        prices = list(sector_means(banks,0,short,shared))
        p = len(pivots)
        assert max(entry[2] for entry in prices) == p*value
        assert sum(entry[2] for entry in prices)/len(prices) >= p*(value/2-Fraction(1,k))
        cheap = [entry for entry in prices if entry[2] == 0]
        assert len(cheap) == 1
        if groups == 1:
            assert sorted(entry[2] for entry in prices) == [0,p*value]
        perfect = word_at_mean(banks,cheap[0][1],short)
        assert minimized_loss(banks,perfect) == 0
        assert max(exposure(banks,move) for move in short) <= 60
        native = []
        if (k,groups) == (30,1):
            for entry in (cheap[0][1],0):
                ext = {v: entry>>(v-1)&1 for v in range(1,width+1)}
                ordinary = optimal_word(rows,ext)
                native.append(hidden_scores(rows,ordinary,63385))
        results.append((p,len(shared),[str(entry[2]/p) for entry in prices],native))
    return results


def phase_type_rates():
    theta = Fraction(377487360,827655853)
    rates = []
    for groups in (64,256,1024,4096,16384):
        last = (groups*theta.numerator-1)//theta.denominator
        coefficient = total = 1
        for j in range(last):
            coefficient = coefficient*(groups-j)//(j+1)
            total += coefficient
        q = last/groups
        divergence = q*log(2*q)+(1-q)*log(2*(1-q))
        rate = log(2)-log(total)/groups
        assert divergence-1e-12 <= rate <= divergence+log(groups+1)/groups+1e-12
        rates.append((groups,round(rate,8)))
    return rates


if __name__ == "__main__":
    print("Exact conditional atom scores, minimum phase-dimension checks and returned words", independent_prices())
    print("Connected groups: pivots, shared bits, exact per-pivot sector means, native scores", connected_controls())
    print("Exact binomial phase-count rates at increasing group counts", phase_type_rates())
