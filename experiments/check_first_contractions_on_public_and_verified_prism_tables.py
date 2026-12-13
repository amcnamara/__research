"""Test genuine contractible directions, impossible ones and the physical hooks."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from random import Random

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_near_uniform_protected_syndromes_by_affine_sampling import injection_tensor
from check_public_pairs_after_omitting_one_binary_form import build, decoder, mask
from extracting_a_selection_from_a_verified_public_syndrome_pair import (
    checked_difference, forms, greedy, left_inverse, power, verified_selection, weight,
)
from near_uniform_protected_syndromes_by_affine_sampling import (
    Field, contraction, parameters, symbol,
)
from verifying_a_public_pair_without_a_supplied_lift import split, xor


def physical():
    dec = decoder()
    for sign, loose in product((0, 1), repeat=2):
        model, w, h = build(dec, sign, loose)
        rows = rows_of(model)
        def image(word):
            return bytearray(syndrome(rows, np.frombuffer(word, dtype=np.uint8)))
        sigma = bytearray(model.size)
        for i in model.ones:
            sigma[i] = 1
        # Positive control. The address generator uses the known direction.
        # The reverse call only gets the public shift, layout and first address.
        v = split(model, [i for i,b in enumerate(w) if b])
        rhs = image(v)
        expected = model.lift(mask(w))
        assert image(expected) == sigma
        start = xor(rhs, sigma) if sign else rhs
        recovered = verified_selection(model, dec, sigma, start, 2, 2, (2,).__contains__,
                                       small_table=True)
        assert recovered == 2
        assert expected[model.marker] == sign
        assert left_inverse(h.__getitem__, Field(4), 2, 2, small_table=True) == {(0,0),(1,1)}
        if loose:
            # Both words short but the archived verifier declines the second one.
            public = bytearray(model.size)
            for i in range(len(model.triples)):
                j = model.fixed + 3*i*model.k
                public[j:j+24] = bytes([1])*24
            assert max(sum(public),sum(xor(public,expected))) <= model.t
            assert checked_difference(model,dec,sigma,image(public)) is None
        print("verified pair",sign,loose,model.size,model.t,sum(v),sum(xor(v,expected)),
              recovered,flush=True)

def direct_inverse():
    rng = Random(1371)
    count = 0
    for q,length,order in ((4,2,2), (4,3,4), (16,6,3), (16,5,4)):
        field = Field(q)
        full = tuple(combinations_with_replacement(range(length), order))
        for _ in range(6):
            support = {x for x in full if rng.randrange(2)}
            def at(j):
                nonlocal count
                count += 1
                assert 0 <= j < q**(4*order)
                origin, last = divmod(j, q**(2*order+1))
                assert last < q
                coords = [(origin//q**k)%q for k in reversed(range(2*order-1))]
                return (symbol(field, length, support, coords) & last).bit_count()%2
            assert left_inverse(at,field,length,order) == support
    print("left inverse, public reads", count)


def pigeon():
    for bit in (0,1):
        n, real, fake = injection_tensor(3,bit)
        assert n == 51
        answer = power(real)
        assert answer & 3 == 1 << bit
        probes = [((1<<n)-1)^x for x in range(4096)]
        field = Field(4096)
        encoded = [field.form(x,h,n) for x in range(4) for h in range(128)]
        for table, counts in zip((real,fake,real^fake),
                                  ((2048,0,2048),(0,4032,64),(32,4032,32)),strict=True):
            results = []
            for batch in (probes, encoded):
                # Independent precomputation of each single-coordinate slice.
                slices = {i:contraction(table,1<<i) for i in range(n)}
                tally = [0,0,0]
                for j,form in enumerate(batch):
                    child = set()
                    for i in range(n):
                        if (form>>i)&1:
                            child ^= slices[i]
                    if j%233 == 0:
                        assert child == contraction(table,form)
                    a = power(child)
                    if a is not None:
                        assert a == answer and (a&form).bit_count()%2 == 1
                    tally[0 if a else 1 if child else 2] += 1
                results.append(tuple(tally))
            assert results[0] == counts
            print("selector, support, ordinary/encoded rank-one, higher, zero",
                  bit,len(table),*results)


def words(k):
    # One positive and one negative label per independent bit.
    return [tuple(2*j+((x>>j)&1) for j in range(k)) for x in range(1<<k)]


def tensor(choices,d):
    result = set()
    for support in choices:
        result.symmetric_difference_update(combinations_with_replacement(support,d))
    return result


def scaled():
    # Different selections, a genuine greedy step and equal-target affine noise.
    field = Field(4)
    axis = Counter(forms(field,4))
    found = Counter()
    for d in range(2,6):
        for bits in range(1,16):
            support = [a for j,a in enumerate(words(2)) if bits>>j&1]
            table = tensor(support,d)
            trace = []
            got = greedy(table,axis,trace)
            if got:
                assert got in {sum(1<<v for v in x) for x in support}
                assert all((got&form).bit_count()%2 for form,_ in trace)
            for form,cost in trace:
                child = contraction(table,form)
                if cost is not None:
                    assert weight(child,axis) == cost
                    assert all(weight(nxt,axis)>=cost
                               for f in axis if (nxt:=contraction(table,f)))
                    found["least weight"] += 1
                table = child
            found["solved"] += int(got is not None)
    print("shortened field axis",dict(found))

def profile(j,r):
    """Probability of an odd affine system count on an r-dimensional cube."""
    if r > j:
        return F(0)
    return F(2**r,2**j)*prod(1-F(2**i,2**j) for i in range(r))


def moment_test():
    k = 3
    size = 1<<k
    full = (1<<size)-1
    masks = [sum((1<<x) for x in range(size) if (x&a).bit_count()%2 == b)
             for a,b in product(range(size),range(2))]
    tests = [[sum(1<<x for x in range(size) if x&a==a)
              for a in range(size) if a.bit_count()==r] for r in range(k+1)]

    def least(s):
        return next(r for r,subsets in enumerate(tests)
                    if any((s&t).bit_count()%2 for t in subsets))

    # Direct uniform contractions via all distinct restrictions to the cube.
    scores = [s.bit_count()%2 for s in range(full+1)]
    rounds = {}
    for d in range(1,7):
        scores = [sum(scores[s&f] for f in masks) for s in range(full+1)]
        for r in range(min(d,k)+1):
            prices = [F(scores[s],len(masks)**d) for s in range(1,full+1) if least(s)==r]
            assert min(prices) == profile(d,r)
            rounds[d,r] = len(prices), prices.count(min(prices))
        for s in range(1,full+1):
            assert bool(scores[s]) == (least(s)<=d)

    # Every first contraction including affine forms, on the full normalized slice.
    wins = Counter()
    supports = words(k)
    for s in range(1,full+1):
        if s.bit_count()%2==0:
            continue
        count = 0
        for mask in masks:
            child = tensor((p for j,p in enumerate(supports) if (s&mask)>>j&1),2)
            got = power(child)
            if got is not None:
                x = sum(((got>>(2*j+1))&1)<<j for j in range(k))
                assert mask>>x&1
                count += 1
        wins[count>0] += 1
    print("uniform moment costs, sharp",sum(n for n,_ in rounds.values()),
          sum(n for _,n in rounds.values()),"all first contractions",dict(wins))


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            h = row.bit_length()-1
            if h not in pivots:
                pivots[h] = row
                break
            row ^= pivots[h]
    return len(pivots)


def affine_cost():
    # Verify the second-moment loss on every affine slice through two tests.
    k = 6
    products = [sum((((x>>i)&1)*((x>>j)&1)) << b
                    for b,(i,j) in enumerate(combinations_with_replacement(range(k),2)))
                for x in range(1<<k)]
    masks = [sum(1<<x for x in range(1<<k) if (a&x).bit_count()%2==b)
             for a,b in product(range(1<<k),range(2))]
    tested = 0
    for mask in {x&y for x,y in product(masks,repeat=2)}-{0}:
        h = mask.bit_count().bit_length()-1
        image = [p for x,p in enumerate(products) if mask>>x&1]
        assert len(image)==1<<h and h>=k-2
        assert rank(p^image[0] for p in image[1:]) == h+comb(h,2)
        tested += 1
    print("distinct nonempty affine slices",tested)


def parameters_test():
    d,m,q,b = parameters(123,F(1,100))
    assert (d,m,q)==(20,649,65536)
    gamma = F(3201,12800)
    limit = gamma/(m*(F(63,64)-2*gamma))
    alpha = F(3,2)**(d-1)*F(63,128)**d
    threshold = F(63,64)**d*profile(d,12)
    assert limit < F(1,1250) and limit < F(52,100)*alpha
    assert F(63,64)**d*profile(d,11) < 2*limit < threshold
    assert F(m*257,2**d) < F(1,4)
    for j in range(1,d+1):
        for r in range(1,j+1):
            a,c = profile(j-1,r-1), profile(j-1,r)
            assert a>=c/2
            assert profile(j,r) == (1-F(1,2**r))*a+F(1,2**(r+1))*c
            assert profile(j,r) >= profile(j,r-1)
    print("price, alpha, density ratio, 12th-order lower",*[float(x) for x in
          (limit,alpha,limit/alpha,threshold)])



def no_first_contraction():
    # Four independent bits. In degree three the complement gives the
    # same moments, so choose the representative omitting vertex 15.
    k = 4
    size = 1<<k
    subset = range(size)
    single = [sum(1<<x for x in subset if x>>j&1) for j in range(k)]
    masks = [sum(1<<x for x in subset if (a&x).bit_count()%2==b)
             for a,b in product(range(size),range(2))]
    def gives_power(s):
        if not s.bit_count()%2:
            return None
        ans = sum(((s&f).bit_count()%2)<<i for i,f in enumerate(single))
        for i,j in combinations(range(k),2):
            if (s&single[i]&single[j]).bit_count()%2 != (ans>>i)&(ans>>j)&1:
                return None
        return ans
    answers = [gives_power(s) for s in range(1<<size)]
    census = Counter()
    first_failure = None
    for s in range(1<<(size-1)):
        if s.bit_count()%2:
            hits = 0
            for mask in masks:
                x = answers[s&mask]
                if x is not None:
                    assert mask>>x&1
                    hits += 1
            if not hits and first_failure is None:
                first_failure = s
            census[hits] += 1
    assert census[0]==4480 and sum(census.values())==16384 and first_failure==0x357
    selectors = words(k)
    table = tensor((p for j,p in enumerate(selectors) if first_failure>>j&1),3)
    for f in range(1<<(2*k)):
        assert power(contraction(table,f)) is None
    print("four-bit contraction census",sorted(census.items()),hex(first_failure))


if __name__ == "__main__":
    parameters_test()
    direct_inverse()
    scaled()
    pigeon()
    moment_test()
    affine_cost()
    no_first_contraction()
    physical()
