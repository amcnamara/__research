"""Exact positive Fourier weights, literal affine measurements and two-reply witness extraction."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random
from unittest.mock import patch

from check_matching_energy_queries_on_sibling_restrictions import gap_control, sat, satisfies
from check_three_gibbs_levels_on_adjacent_sat_restrictions import CORNERS
from check_weak_numerical_lists_for_isolated_sat_measurements import NativeBank, first_hash_keeps
from equality_of_recoded_physical_measurement_replies import (
    collision_sample, collision_word, difference_word, physical_report, recoded_predicates,
    verified_from_recoded_reports, word_from_certified_differences,
)
from mask_only_estimates_for_sparse_physical_checks import blind_success


def walsh(values):
    """Unnormalized binary Walsh transform in packed little-endian order."""
    out = list(values)
    stride = 1
    while stride < len(out):
        for base in range(0, len(out), 2*stride):
            for left in range(base, base+stride):
                right = left+stride
                out[left], out[right] = out[left]+out[right], out[left]-out[right]
        stride *= 2
    return out


def outer(subset, test, width, columns):
    return sum(test << (i*columns) for i in range(width) if subset >> i & 1)


def rows_of(packed, width, columns):
    return tuple((packed >> (columns*i)) & ((1 << columns)-1) for i in range(width))


def span(rows):
    values = {0}
    for row in rows:
        values |= {v ^ row for v in values}
    return values


def apply(rows, word):
    return sum(((row & word).bit_count() % 2) << i for i, row in enumerate(rows))


def fixture(width, columns, word, signs, offset, mode):
    size = 1 << (width*columns)
    codomain = 1 << width
    y_of = [(offset+sum(a for i,a in enumerate(signs) if v>>i&1)) % 3 for v in range(codomain)]
    by_value = [[0, 0, 0] for _ in range(codomain)]
    law = []
    hits = 0
    for matrix in range(size):
        value = apply(rows_of(matrix, width, columns), word)
        truth = y_of[value]
        row = [0, 0, 0]
        if mode == 'modal':
            row[max(range(3), key=y_of.count)] = 10
        elif mode == 'shifted':
            row[(truth+1) % 3] = 10
        elif mode == 'noisy':
            row[truth], row[(truth+1) % 3] = 4, 6
        elif mode == 'nuisance':
            row[truth] = 5
            row[(matrix.bit_count()+matrix % 3) % 3] += 5
        else:
            row[truth] = 10
        hits += row[truth]
        law.append(row)
        for y in range(3):
            by_value[value][y] += row[y]
    transformed = [walsh(row[y] for row in law) for y in range(3)]
    powers = [F(sum(t[b]**2 for t in transformed), (10*size)**2) for b in range(size)]
    true_m = sum(powers[outer(a, word, width, columns)] for a in range(1, codomain))
    denominator = 10*size//codomain
    cond_m = sum(F(sum(row[y]**2 for row in by_value), codomain*denominator**2)
                 - F(sum(row[y] for row in by_value)**2, (10*size)**2) for y in range(3))
    assert true_m == cond_m
    delta = F(hits, 10*size)-blind_success(width)
    variance = 1-sum(F(y_of.count(y), codomain)**2 for y in range(3))
    assert max(delta, 0)**2 <= true_m*variance

    spectral = [F(0)]*(1 << columns)
    for b, power in enumerate(powers):
        space = span(rows_of(b,width,columns))
        for u in space:
            spectral[u] += power/len(space)
    direct = []
    for test in range(1 << columns):
        total = 0
        for a in range(codomain):
            move = outer(a,test,width,columns)
            total += sum(sum(p*q for p,q in zip(row,law[matrix ^ move]))
                         for matrix,row in enumerate(law))
        direct.append(F(total, 100*size*codomain))
    assert [f/len(direct) for f in walsh(direct)] == spectral
    assert sum(spectral) == direct[0] <= 1 and spectral[word] >= true_m/2
    prefixes = 0
    for length in range(columns+1):
        mask = (1 << length)-1
        for prefix in range(1 << length):
            estimated = sum((-1)**((t & prefix).bit_count())*direct[t] for t in range(mask+1))/(mask+1)
            assert estimated == sum(f for u,f in enumerate(spectral) if u & mask == prefix)
            prefixes += 1
    return F(hits,10*size), true_m, spectral, prefixes


def exact_spectra():
    laws = entries = prefixes = 0
    for width,columns,word in ((1,2,2),(2,3,5),(3,3,5),(4,2,3)):
        sign_bank = list(product((1,2),repeat=width)) if width <= 2 else [(1,)*width,(1,2)*(width//2)+(1,)*(width%2)]
        for signs,offset,mode in product(sign_bank,range(3),('exact','shifted','noisy','modal','nuisance')):
            success,m,power,tested = fixture(width,columns,word,signs,offset,mode)
            if mode == 'modal':
                assert success == blind_success(width) and m == 0
            if mode == 'shifted':
                assert success == 0 and m > 0
            if width == 3 and signs == (1,1,1) and mode in ('shifted','exact'):
                assert power[0] == F(43,64) and power[word] == F(21,64)
                assert sum(v>0 for v in power) == 2
            laws += 1
            entries += len(power)
            prefixes += tested
    return laws,entries,prefixes


def privacy_controls():
    count = 0
    for width,columns in product(range(1,5),range(2,5)):
        size = 1 << (columns*width)
        image = 1 << width
        # Reply with the entire public matrix. Distinct parity fibers have disjoint label support.
        true_m = F(image-1,size)
        if size <= 256:
            word = (1 << (columns-1)) | 1
            target = [apply(rows_of(x,width,columns),word) for x in range(size)]
            actual = sum(F(1,sum(v==target[x] for v in target)*size)-F(1,size**2) for x in range(size))
            assert actual == true_m
        h = [F(1)] + [F(1,image)]*((1<<columns)-1)
        assert all(c/(1<<columns) == F(image-1,image*(1<<columns)) for c in walsh(h)[1:])
        count += 1
    # Independent offsets on paired calls erase a perfect signal. One shared offset preserves it.
    words = list(product(range(3),repeat=2))
    for u,v in words:
        shared = sum((u+b)%3 == (v+b)%3 for b in range(3))
        distinct = sum((u+a)%3 == (v+b)%3 for a,b in words)
        assert shared == 3*(u==v) and distinct == 3
    return count,len(words)


def literal_pins():
    rng = Random(925611)
    old = ((1,-2,3),(-1,2,-3))
    hidden = list(product((0,1),repeat=3))
    checked = 0
    for width in (1,2,3,5):
        for _ in range(8):
            matrix = tuple(rng.getrandbits(4) for j in range(width))
            signs = tuple(1+rng.randrange(2) for j in range(width))
            offset = rng.randrange(3)
            broad,narrow = recoded_predicates(old,3,matrix,signs,offset)
            assert all(len(c) == 3 and len(set(map(abs,c))) == 3 for c in broad+narrow)
            for word in hidden:
                pins = tuple((i if b else -i,) for i,b in enumerate(word,1))
                known = 8 + sum(b << j for j,b in enumerate(word))
                v = apply(matrix,known)
                code = (offset+sum(a for i,a in enumerate(signs) if v>>i&1)) % 3
                for formula,limit in ((broad,1),(narrow,0)):
                    assert sat(pins+formula) == (satisfies(old,word) and code<=limit)
                    checked += 1
            sat.cache_clear()
    return checked


def native_comparisons():
    witness = (0,1,1)
    unique = tuple(c for c in CORNERS if satisfies((c,),witness))
    packed = 8 + sum(bit << j for j,bit in enumerate(witness))
    measured = draws = 0
    extracted = []
    for dec in (False, True):
        bank = NativeBank(dec)
        def wrong_number(record):
            actual = bank.actual((record,))[0]
            return bank.values[(actual+1)%3]
        observed = cache(physical_report(unique,3,gap_control,wrong_number,dec))
        for row,sign,b in product(range(16),(1,2),range(3)):
            gold = (b+sign*((row & packed).bit_count()%2))%3
            assert observed((row,),(sign,),b) == (gold+1)%3
            measured += 1
            sat.cache_clear()
        rng = Random(99081+int(dec))
        def comparison(t):
            nonlocal draws
            draws += 1
            return collision_sample(t,3,1,observed,rng)
        recovered = collision_word(3,comparison,F(1,4),lambda w:satisfies(unique,w),rng)
        assert recovered == witness and observed.cache_info().currsize == 96
        certified = word_from_certified_differences(3,lambda t:1-comparison(t),F(1,4),
                                                    lambda w:satisfies(unique,w),rng)
        assert certified == witness
        extracted.append(recovered)
    return measured,draws,extracted


def direct_comparisons():
    tests = 0
    for width in range(1,6):
        size = 1 << width
        counts = Counter(z.bit_count()%3 for z in range(size))
        equal = F(1,2) + sum(F(x*x,2*size**2) for x in counts.values())
        assert equal == (2+F(1,4**width))/3
        # All decisions from the four formal pairs (orthogonal flag,actual difference).
        for rule in range(16):
            success = signal = F(0)
            for odd in range(2):
                for v,a in product(range(size),repeat=2):
                    changed = int(v.bit_count()%3 != (v^(a if odd else 0)).bit_count()%3)
                    decision = rule >> (2*odd+changed) & 1
                    success += int(decision==changed)
                    signal += (2*odd-1)*decision
            assert success/(2*size**2)-equal <= signal/(2*size**2)
            tests += 1
    rng = Random(400671)
    word = 13
    verify = lambda w: w == (1,0,1)
    calls = 0
    def comparison(t):
        nonlocal calls
        calls += 1
        # Probability of a true difference at an odd test for a three-bit signed sum.
        return bool((t & word).bit_count()%2 and rng.randrange(32) < 21)
    assert difference_word(3,comparison,F(21,64),verify,rng) == (1,0,1)
    for variables in range(3,12):
        hidden = (1 << variables) | 5
        old = tuple(hidden >> j & 1 for j in range(variables))
        def cert(t):
            return (t & 3)==0 and (t & hidden).bit_count()%2
        assert word_from_certified_differences(variables,cert,F(1,8),lambda w:w==old,rng) == old
        assert word_from_certified_differences(variables,lambda t:True,1,lambda w:False,rng) is None
    return tests,calls,9


def isolated_entry_point():
    witness = (0,1,1)
    unique = tuple(c for c in CORNERS if satisfies((c,),witness))
    seed = next(i for i in range(64) if first_hash_keeps(witness,i))
    entries = records = 0
    for dec in (False,True):
        bank = NativeBank(dec)
        def numeric(record):
            return bank.exact((record,))[0][0]
        def fixture_report(*args):
            # The oracle and the finite compiler here are deterministic. Memoize the complete
            # physical computations only on identical inputs inside a single isolation attempt.
            uncached = physical_report(*args)
            @cache
            def read(matrix,signs,offset):
                nonlocal records
                records += 1
                value = uncached(matrix,signs,offset)
                sat.cache_clear()
                return value
            return read
        with patch('equality_of_recoded_physical_measurement_replies.physical_report', fixture_report):
            for rows, expected in ((unique,witness),(CORNERS,None)):
                actual = verified_from_recoded_reports(rows,3,1,F(1,2),gap_control,numeric,dec,
                                                       Random(seed),attempts=1)
                assert actual == expected
                entries += 1
    return entries,records


def growing_control():
    rng = Random(310947)
    n, width, witness = 5, 97, 42
    hits = Counter()
    for test in range(1 << n):
        def label(rows,signs,offset):
            z = (offset+sum(a*((r & witness).bit_count()%2) for r,a in zip(rows,signs))) % 3
            return (z+1+offset) % 3
        for _ in range(120):
            hits[test] += collision_sample(test,n,width,label,rng)
        if not (test & witness).bit_count()%2:
            assert hits[test] == 120
        else:
            assert hits[test] < 85
    return width,sum(hits.values()),32*120


if __name__ == '__main__':
    print('Exact conditional laws, nonnegative Fourier masses and prefix sums',exact_spectra())
    print('Disjoint fibers with tiny collision gain and offset controls',privacy_controls())
    print('Proper affine-output predicates under original word pins',literal_pins())
    print('Cyclically mislabeled native estimates, measured pairs, verified witnesses',native_comparisons())
    print('Direct comparison limits, measured autocorrelation calls, restricted certificate banks',direct_comparisons())
    print('Verified entry points on isolated YES and NO, distinct native calculations',isolated_entry_point())
    print('Long checksums, equal pairs and all comparisons',growing_control())
